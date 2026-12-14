import MathIR.YM.SU2PeriodicGlueballVacuumWindow
import MathIR.YM.WilsonTimeMomentCertificate

/-!
# Periodic Wilson measurements and canonical vacuum moments

On the same finite spatial slice, the vacuum column of the physical
transfer eigenbasis is the canonical spectral moment of the marked
ground-state vector. This lets a corrected periodic difference use the
existing canonical interior-window certificate.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballVisibleWeight
open MathIR.YM.SU2PeriodicGlueballVacuumWindow
open MathIR.YM.BridgeTwoMarkedThermalToVacuum
open MathIR.YM.CanonicalTwoTimeWindow

namespace MathIR.YM.SU2PeriodicGlueballCanonicalMoments

noncomputable section

variable (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
  (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)

private theorem obsToL2_scalar (c : ℝ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    obsToL2 S (c • f) = c • obsToL2 S f := by
  apply Lp.ext
  filter_upwards [obsToL2_coeFn_ae S (c • f), Lp.coeFn_smul c (obsToL2 S f),
    obsToL2_coeFn_ae S f] with U h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]
  rfl

/-- Bounded normalized-transfer powers lift to the same normalized powers on the
full Haar Hilbert space. -/
theorem obsToL2_norm_pow (g : BoundedMeasurableObs (SpatialConfig S)) (n : ℕ) :
    obsToL2 S (((transferOpNorm E) ^ n) g) =
      (E.r0⁻¹)^n • ((transferOpL2 S β)^n) (obsToL2 S g) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ' (transferOpL2 S β),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      change obsToL2 S (E.r0⁻¹ • transferOp S β (((transferOpNorm E)^n) g)) = _
      rw [obsToL2_scalar, ← transferOpL2_obsToL2, ih, map_smul, smul_smul, pow_succ']

/-- Marking the physical vacuum agrees with multiplying the canonical ground
function before passing to the Haar Hilbert space. -/
theorem marked_groundState_eq_Lp :
    (sliceMulPhysOp S f hf (psi0Phys S E) : Lp ℝ 2 (sliceHaar S)) =
      obsToL2 S (E.ψ0 * f) := by
  change sliceMulOpL2 S f (obsToL2 S E.ψ0) = _
  rw [sliceMulOpL2_obsToL2]
  congr 1
  ext x
  exact mul_comm _ _

private theorem canonical_grounded_as_power (n : ℕ) :
    canonCorr E (E.ψ0 * f) n =
      (E.r0⁻¹)^n *
        ⟪sliceMulPhysOp S f hf (psi0Phys S E),
          ((physTransferOpL2 S β)^n) (sliceMulPhysOp S f hf (psi0Phys S E))⟫ := by
  unfold canonCorr
  rw [← obsToL2_inner, obsToL2_norm_pow S E, ← marked_groundState_eq_Lp S E f hf,
    ← physTransferOpL2_pow_coe, inner_smul_right, Submodule.coe_inner]

private theorem eigenvec_zero_eq_vacuum_unit :
    ∃ c : ℝ, c ^ 2 = 1 ∧ physEigenvec S hβ 0 = c • psi0Phys S E := by
  have he : physTransferOpL2 S β (physEigenvec S hβ 0) = E.r0 • physEigenvec S hβ 0 := by
    rw [(physTransferOpL2_spectral S hβ).2.2.2.1 0, (physEigenval_zero_eq_r0 S hβ E).1]
  have hs := physTransferOpL2_r0_eigenspace_simple S hβ E (physEigenvec S hβ 0) he
  let c := ⟪psi0Phys S E, physEigenvec S hβ 0⟫
  refine ⟨c, ?_, hs⟩
  have hn := (physTransferOpL2_spectral S hβ).2.2.2.2.1.1 (physZeroIdx S hβ E)
  change ‖physEigenvec S hβ 0‖ = 1 at hn
  change physEigenvec S hβ 0 = c • psi0Phys S E at hs
  rw [hs, norm_smul, psi0Phys_norm, mul_one, Real.norm_eq_abs] at hn
  rw [← sq_abs, hn, one_pow]

/-- The marked vacuum-column coefficient squared can be computed using the
canonical positive ground vector. The eigenbasis choice of its sign cancels. -/
theorem vacuumColumnWeight_eq_groundCoeff_sq (j : physPosIdx S hβ) :
    sliceMulWeights S hβ f hf j (physZeroIdx S hβ E) =
      ⟪physEigenvec S hβ j.1, sliceMulPhysOp S f hf (psi0Phys S E)⟫ ^ 2 := by
  let v := sliceMulPhysOp S f hf (psi0Phys S E)
  obtain ⟨c, hc, he⟩ := eigenvec_zero_eq_vacuum_unit S hβ E
  change ⟪physEigenvec S hβ j.1, sliceMulPhysOp S f hf (physEigenvec S hβ 0)⟫ ^ 2 = _
  have hs : ⟪physEigenvec S hβ j.1, c • v⟫ = c * ⟪physEigenvec S hβ j.1, v⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  rw [he, map_smul]
  change ⟪physEigenvec S hβ j.1, c • v⟫ ^ 2 = _
  rw [hs, mul_pow, hc, one_mul]

/-- At a positive time separation, the canonical ground-state correlation and
the positive-eigenvalue vacuum column of the periodic trace are the same quantity. -/
theorem canonical_moment_eq_physical_vacuum_column (n : ℕ) (hn : 0 < n) :
    canonCorr E (E.ψ0 * f) n = vac (physExcitationEnergy S hβ E)
      (sliceMulWeights S hβ f hf) (n : ℝ) (physZeroIdx S hβ E) := by
  let v := sliceMulPhysOp S f hf (psi0Phys S E)
  rw [canonical_grounded_as_power S E f hf, physTransferOpL2_pow_quadratic_eq_tsum S hβ n hn,
    ← tsum_mul_left]
  change (∑' j : physPosIdx S hβ, (E.r0⁻¹)^n *
      (physEigenval S hβ j.1 ^ n * ⟪physEigenvec S hβ j.1, v⟫ ^ 2)) = _
  unfold vac BridgeTwoMarkedThermalToVacuum.inner
  apply tsum_congr
  intro j
  have hweight := vacuumColumnWeight_eq_groundCoeff_sq S hβ E f hf j
  have hx : (E.r0⁻¹)^n * physEigenval S hβ j.1 ^ n =
      Real.exp (-((n : ℝ) * physExcitationEnergy S hβ E j)) := by
    rw [← mul_pow, mul_comm, ← div_eq_mul_inv, ← transferValue_eq_ratio S hβ E,
      transferValue_pow]
  rw [← mul_assoc, hx, hweight]

/-- A strictly positive canonical first difference forces a positive-energy
mode with nonzero marked vacuum overlap in the physical eigenbasis. -/
theorem exists_excited_vacuum_weight_of_firstDifference
    (hd : 0 < canonCorr E (E.ψ0 * f) 1 - canonCorr E (E.ψ0 * f) 2) :
    ∃ j : physPosIdx S hβ, 0 < physExcitationEnergy S hβ E j ∧
      0 < sliceMulWeights S hβ f hf j (physZeroIdx S hβ E) := by
  rw [canonical_moment_eq_physical_vacuum_column S hβ E f hf 1 (by decide),
    canonical_moment_eq_physical_vacuum_column S hβ E f hf 2 (by decide)] at hd
  by_contra! hn
  have hcol : vac (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf) 1
        (physZeroIdx S hβ E) =
      vac (physExcitationEnergy S hβ E) (sliceMulWeights S hβ f hf) 2
        (physZeroIdx S hβ E) := by
    unfold vac BridgeTwoMarkedThermalToVacuum.inner
    apply tsum_congr
    intro j
    rcases eq_or_lt_of_le (physExcitationEnergy_nonneg S hβ E j) with hE | hE
    · change 0 = physExcitationEnergy S hβ E j at hE
      simp [← hE]
    · have hw := le_antisymm (hn j hE)
        (sliceMulWeights_nonneg S hβ f hf j (physZeroIdx S hβ E))
      simp [hw]
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hd
  exact hd.ne' (sub_eq_zero.mpr hcol)

/-- The coincident vacuum moment retains the transfer null space. -/
theorem canonical_moment_zero_eq_vacuum_norm :
    canonCorr E (E.ψ0 * f) 0 =
      ‖sliceMulPhysOp S f hf (physEigenvec S hβ 0)‖ ^ 2 := by
  obtain ⟨c, hc, he⟩ := eigenvec_zero_eq_vacuum_unit S hβ E
  rw [canonical_grounded_as_power S E f hf, pow_zero, one_mul, pow_zero,
    one_apply_eq_self, real_inner_self_eq_norm_sq, he, map_smul, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, hc, one_mul]

/-- The forward/backward vacuum arm of the finite-period difference is
bounded by the same difference in canonical vacuum moments. -/
theorem vacuumArm_le_canonical_difference (R t s : ℕ) (ht : 0 < t) :
    vacuumArm S hβ E f hf R t s ≤
      canonCorr E (E.ψ0 * f) t - canonCorr E (E.ψ0 * f) (t + s) := by
  rw [canonical_moment_eq_physical_vacuum_column S hβ E f hf t ht,
    canonical_moment_eq_physical_vacuum_column S hβ E f hf (t + s) (by omega)]
  let a := transferValue S hβ E
  let w := sliceMulWeights S hβ f hf
  let i₀ := physZeroIdx S hβ E
  let energies := physExcitationEnergy S hβ E
  have hw : ∀ j i, 0 ≤ w j i := sliceMulWeights_nonneg S hβ f hf
  have hE : ∀ i, 0 ≤ energies i := physExcitationEnergy_nonneg S hβ E
  have hcol : ∀ i, Summable (fun j => w j i) := fun i =>
    (physTransferOpL2_endpoint_parseval_split S hβ
      (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))).1
  have hs₁ := summable_inner_terms hE hw hcol (Nat.cast_nonneg t) i₀
  have hs₂ := summable_inner_terms hE hw hcol (Nat.cast_nonneg (t+s)) i₀
  let k (j : physPosIdx S hβ) :=
    a j ^ t * (1 - a j ^ s) * (1 - a j ^ (R - (2*t+s))) * w j i₀
  have hx0 (j : physPosIdx S hβ) : 0 ≤ a j := (Real.exp_pos _).le
  have hx1 (j : physPosIdx S hβ) : a j ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hE j))
  have hp₁ (j : physPosIdx S hβ) :
      Real.exp (-((t : ℝ) * energies j)) = a j ^ t := by
    exact (transferValue_pow S hβ E j _).symm
  have hp₂ (j : physPosIdx S hβ) :
      Real.exp (-(((t+s : ℕ) : ℝ) * energies j)) = a j ^ (t+s) := by
    exact (transferValue_pow S hβ E j _).symm
  have hnn (j : physPosIdx S hβ) : 0 ≤ k j :=
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (hx0 j) _)
      (sub_nonneg.mpr (pow_le_one₀ (hx0 j) (hx1 j))))
      (sub_nonneg.mpr (pow_le_one₀ (hx0 j) (hx1 j)))) (hw j i₀)
  have hle (j : physPosIdx S hβ) : k j ≤
      Real.exp (-((t : ℝ) * energies j)) * w j i₀ -
        Real.exp (-(((t+s : ℕ) : ℝ) * energies j)) * w j i₀ := by
    rw [hp₁, hp₂, pow_add]
    have he : a j ^ t * w j i₀ - (a j ^ t * a j ^ s) * w j i₀ =
      a j ^ t * (1 - a j ^ s) * w j i₀ := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right
        (mul_nonneg (pow_nonneg (hx0 j) _) (sub_nonneg.mpr (pow_le_one₀ (hx0 j) (hx1 j))))
        (sub_le_self _ (pow_nonneg (hx0 j) _))) (hw j i₀)
  change (∑' j, k j) ≤
    (∑' j, Real.exp (-((t : ℝ) * energies j)) * w j i₀) -
      (∑' j, Real.exp (-(((t+s : ℕ) : ℝ) * energies j)) * w j i₀)
  rw [← hs₁.tsum_sub hs₂]
  exact ((hs₁.sub hs₂).of_nonneg_of_le hnn hle).tsum_le_tsum hle (hs₁.sub hs₂)

/-- The finite-period vacuum arm captures a fixed fraction of the same
positive-lag canonical vacuum return. The constant vacuum term is absent
when the mark has zero vacuum diagonal. -/
theorem vacuumArm_ge_canonical_return_of_gap {R k s : ℕ} (hk : 1 ≤ k)
    {M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ physZeroIdx S hβ E → M ≤ physExcitationEnergy S hβ E i)
    (hcenter : sliceMulWeights S hβ f hf (physZeroIdx S hβ E) (physZeroIdx S hβ E) = 0) :
    (1 - Real.exp (-((s : ℝ) * M))) *
        (1 - Real.exp (-((↑(R - (2 * k + s)) : ℝ) * M))) *
        canonCorr E (E.ψ0 * f) k ≤ vacuumArm S hβ E f hf R k s := by
  classical
  let e := physExcitationEnergy S hβ E
  let a := transferValue S hβ E
  let w := sliceMulWeights S hβ f hf
  let i₀ := physZeroIdx S hβ E
  let n := R - (2 * k + s)
  let d (m : ℕ) := 1 - Real.exp (-((m : ℝ) * M))
  let v (j : physPosIdx S hβ) := a j ^ k * w j i₀
  let arm (j : physPosIdx S hβ) := v j * ((1 - a j ^ s) * (1 - a j ^ n))
  have ha₀ (j) : 0 ≤ a j := (Real.exp_pos _).le
  have ha₁ (j) : a j ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (physExcitationEnergy_nonneg S hβ E j))
  have hw (j) : 0 ≤ w j i₀ := sliceMulWeights_nonneg S hβ f hf j i₀
  have hsv : Summable v := by
    have hs := summable_inner_terms (physExcitationEnergy_nonneg S hβ E)
      (sliceMulWeights_nonneg S hβ f hf) (fun i =>
        (physTransferOpL2_endpoint_parseval_split S hβ
          (sliceMulPhysOp S f hf (physEigenvec S hβ i.1))).1) (Nat.cast_nonneg k) i₀
    exact hs.congr (fun j => by dsimp only [v, a, e]; rw [transferValue_pow])
  have hv (j) : 0 ≤ v j := mul_nonneg (pow_nonneg (ha₀ j) _) (hw j)
  have hf₀ (j) (m : ℕ) : 0 ≤ 1 - a j ^ m :=
    sub_nonneg.mpr (pow_le_one₀ (ha₀ j) (ha₁ j))
  have hf₁ (j) (m : ℕ) : 1 - a j ^ m ≤ 1 := sub_le_self _ (pow_nonneg (ha₀ j) _)
  have hsa : Summable arm := hsv.of_nonneg_of_le
    (fun j => mul_nonneg (hv j) (mul_nonneg (hf₀ j _) (hf₀ j _)))
    (fun j => mul_le_of_le_one_right (hv j) (by
      calc (1 - a j ^ s) * (1 - a j ^ n) ≤ 1 * (1 - a j ^ n) :=
             mul_le_mul_of_nonneg_right (hf₁ j s) (hf₀ j n)
           _ ≤ 1 := by simpa using hf₁ j n))
  have hdom (j) (hj : j ≠ i₀) (m : ℕ) : d m ≤ 1 - a j ^ m := by
    dsimp only [d, a]
    rw [transferValue_pow]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (hgap j hj) (Nat.cast_nonneg m)))) 1
  have hd₀ (m : ℕ) : 0 ≤ d m :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg m) hM)))
  have hp (j) : d s * d n * v j ≤ arm j := by
    by_cases hj : j = i₀
    · subst j
      change w i₀ i₀ = 0 at hcenter
      simp [v, arm, hcenter]
    · rw [mul_comm (d s * d n)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hdom j hj s) (hdom j hj n) (hd₀ n) (hf₀ j s)) (hv j)
  have hcanon : canonCorr E (E.ψ0 * f) k = ∑' j, v j := by
    rw [canonical_moment_eq_physical_vacuum_column S hβ E f hf k (by omega)]
    exact tsum_congr (fun j => by dsimp only [v, a]; rw [transferValue_pow])
  have harm : vacuumArm S hβ E f hf R k s = ∑' j, arm j := by
    unfold vacuumArm
    exact tsum_congr (fun j => by dsimp only [arm, v, a, w, n, i₀]; ring)
  rw [hcanon, harm, ← tsum_mul_left]
  exact (hsv.mul_left (d s * d n)).tsum_le_tsum hp hsa

private theorem scaled_periodic_differences_compare_with_thermal_charge {R k s u : ℕ} [NeZero R]
    (hk : 1 ≤ k) (hmidS : 2 * k + s ≤ R) (hmidU : 2 * k + u ≤ R)
    {A M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ physZeroIdx S hβ E → M ≤ physExcitationEnergy S hβ E i)
    (hcenter : sliceMulWeights S hβ f hf (physZeroIdx S hβ E) (physZeroIdx S hβ E) = 0)
    (hxs : 0 ≤ excitedPairContrast S hβ E f hf R k s)
    (hxu : excitedPairContrast S hβ E f hf R k u ≤ A) :
    let e := physExcitationEnergy S hβ E
    let Z := Zth e (R : ℝ)
    let γ := (1 - Real.exp (-((s : ℝ) * M))) *
      (1 - Real.exp (-((↑(R - (2 * k + s)) : ℝ) * M)))
    γ * (Z * (periodicObservation S β f R ⟨k, by omega⟩ -
      periodicObservation S β f R ⟨k + u, by omega⟩) -
        A) ≤
      Z * (periodicObservation S β f R ⟨k, by omega⟩ -
        periodicObservation S β f R ⟨k + s, by omega⟩) := by
  dsimp only
  let e := physExcitationEnergy S hβ E
  let i₀ := physZeroIdx S hβ E
  let C := canonCorr E (E.ψ0 * f) k
  let γ := (1 - Real.exp (-((s : ℝ) * M))) *
      (1 - Real.exp (-((↑(R - (2 * k + s)) : ℝ) * M)))
  have hs := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf hk
    (by omega : k + s < R) hmidS
  have hu := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf hk
    (by omega : k + u < R) hmidU
  have hgs : γ * C ≤ vacuumArm S hβ E f hf R k s :=
    vacuumArm_ge_canonical_return_of_gap S hβ E f hf hk hM hgap hcenter
  have hPos : 0 ≤ canonCorr E (E.ψ0 * f) (k + u) := by
    rw [canonical_moment_eq_physical_vacuum_column S hβ E f hf _ (by omega)]
    exact inner_nonneg (E := e) (sliceMulWeights_nonneg S hβ f hf) _ i₀
  have hgu : vacuumArm S hβ E f hf R k u ≤ C :=
    (vacuumArm_le_canonical_difference S hβ E f hf R k u (by omega)).trans
      (sub_le_self _ hPos)
  have hfactor (m : ℕ) : 0 ≤ 1 - Real.exp (-((m : ℝ) * M)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg m) hM)))
  have hγ : 0 ≤ γ := mul_nonneg (hfactor s) (hfactor (R - (2 * k + s)))
  rw [hs, hu]
  have haux : vacuumArm S hβ E f hf R k u + excitedPairContrast S hβ E f hf R k u - A ≤ C := by
    linarith only [hgu, hxu]
  exact ((mul_le_mul_of_nonneg_left haux hγ).trans hgs).trans
    (le_add_of_nonneg_right hxs)

/-- Compare two raw positive-lag differences of one periodic Wilson
observable. The auxiliary shift can be any pre-midpoint shift. Its only
additive charge uses the excited trace at the full period. -/
theorem scaled_periodic_differences_compare {R k s u : ℕ} [NeZero R]
    (hk : 1 ≤ k) (hmidS : 2 * k + s ≤ R) (hmidU : 2 * k + u ≤ R)
    {B M : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B) (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ physZeroIdx S hβ E → M ≤ physExcitationEnergy S hβ E i)
    (hcenter : sliceMulWeights S hβ f hf (physZeroIdx S hβ E) (physZeroIdx S hβ E) = 0) :
    let e := physExcitationEnergy S hβ E
    let Z := Zth e (R : ℝ)
    let γ := (1 - Real.exp (-((s : ℝ) * M))) *
      (1 - Real.exp (-((↑(R - (2 * k + s)) : ℝ) * M)))
    γ * (Z * (periodicObservation S β f R ⟨k, by omega⟩ -
      periodicObservation S β f R ⟨k + u, by omega⟩) -
        B ^ 2 * excZ e (R : ℝ) (physZeroIdx S hβ E)) ≤
      Z * (periodicObservation S β f R ⟨k, by omega⟩ -
        periodicObservation S β f R ⟨k + s, by omega⟩) := by
  have hR : 2 ≤ R := by omega
  exact scaled_periodic_differences_compare_with_thermal_charge S hβ E f hf hk hmidS hmidU
    hM hgap hcenter (excitedPairContrast_le_full_period_trace S hβ E f hf hR hmidS hB0 hB).1
    (excitedPairContrast_le_full_period_trace S hβ E f hf hR hmidU hB0 hB).2

/-- Compare two raw shifts using the marked excited-state diagonal at the
full period as the auxiliary thermal charge. -/
theorem scaled_periodic_differences_compare_marked {R k s u : ℕ} [NeZero R]
    (hk : 1 ≤ k) (hmidS : 2 * k + s ≤ R) (hmidU : 2 * k + u ≤ R)
    {M : ℝ} (hM : 0 ≤ M)
    (hgap : ∀ i, i ≠ physZeroIdx S hβ E → M ≤ physExcitationEnergy S hβ E i)
    (hcenter : sliceMulWeights S hβ f hf (physZeroIdx S hβ E) (physZeroIdx S hβ E) = 0) :
    let e := physExcitationEnergy S hβ E
    let Z := Zth e (R : ℝ)
    let γ := (1 - Real.exp (-((s : ℝ) * M))) *
      (1 - Real.exp (-((↑(R - (2 * k + s)) : ℝ) * M)))
    γ * (Z * (periodicObservation S β f R ⟨k, by omega⟩ -
      periodicObservation S β f R ⟨k + u, by omega⟩) -
        markedExcitedDiagonal S hβ E f hf R) ≤
      Z * (periodicObservation S β f R ⟨k, by omega⟩ -
        periodicObservation S β f R ⟨k + s, by omega⟩) := by
  have hR : 2 ≤ R := by omega
  exact scaled_periodic_differences_compare_with_thermal_charge S hβ E f hf hk hmidS hmidU
    hM hgap hcenter (excitedPairContrast_le_markedExcitedDiagonal S hβ E f hf hR hmidS).1
    (excitedPairContrast_le_markedExcitedDiagonal S hβ E f hf hR hmidU).2

include hf in
/-- Feed a finite-period all-links Wilson window directly into the existing
canonical measure certificate, with only the full-period excited-trace charge.
The marked vector and transfer normalization are identical at both endpoints. -/
theorem periodic_two_stride_canonical_window {R t : ℕ} [NeZero R]
    (ht : 1 ≤ t) (hmid : 3 * t ≤ R) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (W : Set ℝ) (hW : MeasurableSet W)
    (hsubset : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ^ t ∈ Set.Ioo δ (1 - δ) → x ∈ W) :
    Zth (physExcitationEnergy S hβ E) (R : ℝ) *
        (periodicObservation S β f R ⟨t, by omega⟩ -
          periodicObservation S β f R ⟨2 * t, by omega⟩ -
          δ * (1 - δ) * periodicObservation S β f R 0) ≤
      ((1 - 2 * δ)^2 / 4) * (canonSpec hβ E (E.ψ0 * f) W).toReal +
        B ^ 2 * excZ (physExcitationEnergy S hβ E) (R : ℝ) (physZeroIdx S hβ E) := by
  let coeff := δ * (1 - δ)
  have hcoeff : 0 ≤ coeff := mul_nonneg hδ0 (by linarith)
  have hmid' : 2 * t + t ≤ R := by omega
  have hR : 2 ≤ R := by omega
  have hsplit := scaled_periodic_difference_eq_vacuumArm_add_excited S hβ E f hf ht
    (by omega : t + t < R) hmid'
  have hExc := (excitedPairContrast_le_full_period_trace S hβ E f hf hR hmid' hB0 hB).2
  have hnorm := vacuumNormSq_le_scaled_periodic_zero S hβ E f hf hB0 hB R hR
  rw [← canonical_moment_zero_eq_vacuum_norm S hβ E f hf] at hnorm
  have hnorm' := mul_le_mul_of_nonneg_left hnorm hcoeff
  have hVac := vacuumArm_le_canonical_difference S hβ E f hf R t t ht
  have hwindow :=
    WilsonTimeMomentCertificate.canonical_firstDifference_window hβ E (E.ψ0 * f) t hδ W hW hsubset
  rw [two_mul] at hwindow
  have hfin : (⟨2 * t, by omega⟩ : Fin R) = ⟨t + t, by omega⟩ := by
    apply Fin.ext
    change 2 * t = t + t
    omega
  rw [hfin, mul_sub, hsplit, ← mul_assoc, mul_comm
    (Zth (physExcitationEnergy S hβ E) (R : ℝ)), mul_assoc]
  change _ - coeff * (Zth (physExcitationEnergy S hβ E) (R : ℝ) *
    periodicObservation S β f R 0) ≤ _
  change canonCorr E (E.ψ0 * f) t - canonCorr E (E.ψ0 * f) (t+t) -
    coeff * canonCorr E (E.ψ0 * f) 0 ≤ _ at hwindow
  linarith only [hExc, hVac, hwindow, hnorm']


end

end MathIR.YM.SU2PeriodicGlueballCanonicalMoments

#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.canonical_moment_eq_physical_vacuum_column
#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.exists_excited_vacuum_weight_of_firstDifference

#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.canonical_moment_zero_eq_vacuum_norm
#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.vacuumArm_le_canonical_difference
#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.periodic_two_stride_canonical_window
#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.vacuumArm_ge_canonical_return_of_gap
#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.scaled_periodic_differences_compare

#print axioms MathIR.YM.SU2PeriodicGlueballCanonicalMoments.scaled_periodic_differences_compare_marked
