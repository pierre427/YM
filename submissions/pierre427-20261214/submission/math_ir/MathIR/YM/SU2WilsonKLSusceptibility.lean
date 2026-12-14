import MathIR.YM.SU2MarkedSliceMulPeriodicTraceBridge
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The one-sided Wilson time susceptibility of a vacuum-centered physical
vector is a resolvent moment of the same transfer operator. The zero-time
term retains the transfer kernel, including at zero coupling. -/

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace
open Filter Topology
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.Bridge.CompactGroupOSInstantiation

namespace MathIR.YM.SU2WilsonKLSusceptibility

variable (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
  (E : PrincipalEigenpair S β) (v : physSubspace S)

/-- Vacuum-centered vector of a bounded gauge-invariant spatial mark. -/
def centeredMark (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    physSubspace S :=
  let x := sliceMulPhysOp S f hf (psi0Phys S E)
  x - ⟪psi0Phys S E, x⟫ • psi0Phys S E

theorem centeredMark_orth (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) :
    ⟪psi0Phys S E, centeredMark S E f hf⟫ = 0 := by
  unfold centeredMark
  rw [inner_sub_right]
  let x := sliceMulPhysOp S f hf (psi0Phys S E)
  let g := psi0Phys S E
  have hs : ⟪g, ⟪g, x⟫ • g⟫ = ⟪g, x⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
      ← Submodule.coe_inner, real_inner_self_eq_norm_sq, show ‖g‖ = 1 from psi0Phys_norm S E]
    ring
  exact sub_eq_zero.mpr hs.symm

/-- Normalized transfer moment of the centered vector at lattice time `n`. -/
def corr (n : ℕ) : ℝ :=
  (E.r0⁻¹)^n * ⟪v, (physTransferOpL2 S β ^ n) v⟫

/-- Multiplying a marked state by a scalar scales every transfer moment
by the scalar squared, including its variance at lag zero. -/
theorem corr_smul (d : ℝ) (k : ℕ) : corr S E (d • v) k = d^2 * corr S E v k := by
  simp only [corr, map_smul, Submodule.coe_inner, Submodule.coe_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- One-sided susceptibility, including zero time once. -/
def susceptibility : ℝ := ∑' n : ℕ, corr S E v n

def weight (j : physPosIdx S hβ) : ℝ := ⟪physEigenvec S hβ j.val, v⟫ ^ 2

/-- Excited eigenvalue ratio. The vacuum index has zero weight for a
centered vector and is assigned ratio zero to keep the denominator total. -/
def rate (j : physPosIdx S hβ) : ℝ :=
  if j.val = 0 then 0 else physEigenval S hβ j.val / E.r0

private theorem rate_bounds (j : physPosIdx S hβ) :
    0 ≤ rate S hβ E j ∧ rate S hβ E j ≤ physEigenval S hβ 1 / E.r0 := by
  unfold rate
  split_ifs with hj
  · exact ⟨le_rfl, div_nonneg ((physTransferOpL2_spectral S hβ).1 1) E.r0_pos.le⟩
  · refine ⟨div_nonneg ((physTransferOpL2_spectral S hβ).1 j.val) E.r0_pos.le, ?_⟩
    exact div_le_div_of_nonneg_right
      ((physTransferOpL2_spectral S hβ).2.2.1 (by omega)) E.r0_pos.le

private theorem firstRate_lt_one : physEigenval S hβ 1 / E.r0 < 1 :=
  (div_lt_one E.r0_pos).2 (physEigenval_excited_le_doeblin S hβ E 1 le_rfl).2

private theorem weight_zero_of_centered (hv : ⟪psi0Phys S E, v⟫ = 0)
    (j : physPosIdx S hβ) (hj : j.val = 0) : weight S hβ v j = 0 := by
  have he : physTransferOpL2 S β (physEigenvec S hβ 0) = E.r0 • physEigenvec S hβ 0 := by
    rw [(physTransferOpL2_spectral S hβ).2.2.2.1, (physEigenval_zero_eq_r0 S hβ E).1]
  unfold weight
  rw [hj, physTransferOpL2_r0_eigenspace_simple S hβ E _ he,
    Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner,
    hv, mul_zero, zero_pow (by decide : 2 ≠ 0)]

theorem corr_zero : corr S E v 0 = ‖v‖ ^ 2 := by
  simp [corr]

theorem corr_succ_eq_spectral (hv : ⟪psi0Phys S E, v⟫ = 0) (n : ℕ) :
    corr S E v (n+1) = ∑' j, rate S hβ E j ^ (n+1) * weight S hβ v j := by
  rw [corr, physTransferOpL2_pow_quadratic_eq_tsum S hβ _ (by omega), ← tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hj : j.val = 0
  · change (E.r0⁻¹)^(n+1) * (physEigenval S hβ j.val ^ (n+1) * weight S hβ v j) =
      rate S hβ E j ^ (n+1) * weight S hβ v j
    simp only [weight_zero_of_centered S hβ E v hv j hj, mul_zero]
  · rw [rate, if_neg hj, weight, ← mul_assoc, ← mul_pow, mul_comm E.r0⁻¹, ← div_eq_mul_inv]

private theorem summable_weight :
    Summable (weight S hβ v) := (physTransferOpL2_endpoint_parseval_split S hβ v).1

private theorem summable_rate_moment (m : ℕ) :
    Summable (fun j => rate S hβ E j ^ m * weight S hβ v j) := by
  refine (summable_weight S hβ v).of_nonneg_of_le ?_ ?_
  · exact fun j => mul_nonneg (pow_nonneg (rate_bounds S hβ E j).1 _) (sq_nonneg _)
  · intro j
    have h := rate_bounds S hβ E j
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ h.1 (h.2.trans (firstRate_lt_one S hβ E).le))

include hβ in
private theorem corr_lower_of_power_tangent (hv : ⟪psi0Phys S E, v⟫ = 0)
    (n : ℕ) {q : ℝ} (hq : 0 < q) :
    (1 - ((n + 1 : ℕ) : ℝ)) * q^(n+1) * corr S E v 0 +
      ((n + 1 : ℕ) : ℝ) * q^n * corr S E v 1 ≤ corr S E v (n + 1) := by
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  let r := rate S hβ E
  let w := weight S hβ v
  have hN : 1 ≤ N := by dsimp [N]; exact_mod_cast Nat.succ_pos n
  have hW := summable_weight S hβ v
  have hNorm : (∑' j, w j) ≤ ‖v‖^2 := (physTransferOpL2_endpoint_parseval_split S hβ v).2.1
  have hBounds (j) : 0 ≤ r j ∧ r j ≤ 1 := by
    have h := rate_bounds S hβ E j
    exact ⟨h.1, h.2.trans (firstRate_lt_one S hβ E).le⟩
  have hSummable := summable_rate_moment S hβ E v
  have hOne : Summable (fun j => r j * w j) := by simpa only [pow_one] using hSummable 1
  let A := (1 - N) * q^(n+1)
  let B := N * q^n
  have hPoint (j) : A * w j + B * (r j * w j) ≤ r j ^ (n + 1) * w j := by
    have h := one_add_mul_sub_le_pow
      (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg (hBounds j).1 hq.le)) (n + 1)
    have hScaled := mul_le_mul_of_nonneg_left h (pow_nonneg hq.le (n+1))
    have hPower : q^(n+1) * (r j / q)^(n+1) = r j^(n+1) := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hPower] at hScaled
    calc
      _ = (q^(n+1) * (1 + N * (r j / q - 1))) * w j := by
        dsimp only [A, B]
        rw [pow_succ]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hScaled (sq_nonneg _)
  have hSum := ((hW.mul_left A).add (hOne.mul_left B)).tsum_le_tsum
    hPoint (hSummable (n + 1))
  rw [Summable.tsum_add (hW.mul_left A) (hOne.mul_left B), tsum_mul_left,
    tsum_mul_left] at hSum
  have hA : A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hN) (pow_nonneg hq.le _)
  have hZero := mul_le_mul_of_nonpos_left hNorm hA
  rw [corr_zero, corr_succ_eq_spectral S hβ E v hv n,
    show corr S E v 1 = ∑' j, r j * w j by
      simpa only [Nat.zero_add, pow_one] using corr_succ_eq_spectral S hβ E v hv 0]
  change A * ‖v‖^2 + B * (∑' j, r j * w j) ≤ ∑' j, r j ^ (n + 1) * w j
  linarith only [hSum, hZero]

include hβ in
/-- One-step loss controls every positive-lag canonical moment. The
zero-transfer eigenspace is included in the zero-time variance. -/
theorem corr_lower_of_one_step_loss (hv : ⟪psi0Phys S E, v⟫ = 0) (n : ℕ) :
    corr S E v 0 - ((n + 1 : ℕ) : ℝ) * (corr S E v 0 - corr S E v 1) ≤
      corr S E v (n + 1) := by
  have h := corr_lower_of_power_tangent S hβ E v hv n (q := 1) zero_lt_one
  simp only [one_pow, mul_one] at h
  linarith only [h]

include hβ in
/-- A positive lower bound on the first transfer ratio gives a power-law
lower bound on every positive-lag moment, including the kernel contribution
to the initial variance. -/
theorem corr_pow_lower_of_first_ratio (hv : ⟪psi0Phys S E, v⟫ = 0)
    (n : ℕ) {q : ℝ} (hq : 0 < q) (hFirst : q * corr S E v 0 ≤ corr S E v 1) :
    q^(n+1) * corr S E v 0 ≤ corr S E v (n+1) := by
  have h := corr_lower_of_power_tangent S hβ E v hv n hq
  calc
    _ = (1 - ((n+1 : ℕ) : ℝ)) * q^(n+1) * corr S E v 0 +
        ((n+1 : ℕ) : ℝ) * q^n * (q * corr S E v 0) := by rw [pow_succ]; ring
    _ ≤ (1 - ((n+1 : ℕ) : ℝ)) * q^(n+1) * corr S E v 0 +
        ((n+1 : ℕ) : ℝ) * q^n * corr S E v 1 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hFirst
        (show 0 ≤ ((n+1 : ℕ) : ℝ) * q^n by positivity)) _
    _ ≤ _ := h

private theorem power_ratio_end_pointwise (n : ℕ) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    q * (r^(n+1) - q^(n+1)) ≤ ((n+1 : ℕ) : ℝ) * (r^(n+1+1) - q * r^(n+1)) := by
  rcases eq_or_lt_of_le hr with hzero | hr'
  · subst r
    simpa only [zero_pow (Nat.succ_ne_zero n), zero_pow (Nat.succ_ne_zero (n+1)),
      mul_zero, sub_zero, zero_sub, mul_neg] using neg_nonpos.mpr (mul_nonneg hq (pow_nonneg hq (n+1)))
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h := one_add_mul_sub_le_pow
    (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg hq hr)) (n+1)
  have hScaled := mul_le_mul_of_nonneg_left h (pow_nonneg hr (n+1))
  have hPow : r^(n+1) * (q / r)^(n+1) = q^(n+1) := by
    rw [← mul_pow]
    congr 1
    field_simp [hr'.ne']
  have hFactor : r^(n+1) * (1 + N * (q / r - 1)) =
      r^(n+1) - N * r^n * (r - q) := by
    rw [pow_succ]
    field_simp [hr'.ne']
    ring
  rw [hPow, hFactor] at hScaled
  have hFirst := mul_le_mul_of_nonneg_left (sub_le_comm.mp hScaled) hq
  have hSecond := mul_nonneg (mul_nonneg hN (pow_nonneg hr n)) (sq_nonneg (r-q))
  change _ ≤ N * _
  simp only [pow_succ] at hFirst ⊢
  linarith only [hFirst, hSecond]

include hβ in
/-- A lower bound on the average transfer ratio over a positive window
gives the same lower bound on the first transfer ratio after that window.
The zero-transfer eigenspace remains part of the initial variance. -/
theorem corr_ratio_lower_after_window (hv : ⟪psi0Phys S E, v⟫ = 0)
    (n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (hWindow : q^(n+1) * corr S E v 0 ≤ corr S E v (n+1)) :
    q * corr S E v (n+1) ≤ corr S E v (n+1+1) := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let r := rate S hβ E
  let w := weight S hβ v
  have hN : 0 < N := by dsimp [N]; positivity
  have hW := summable_weight S hβ v
  have hA := summable_rate_moment S hβ E v (n+1)
  have hB := summable_rate_moment S hβ E v (n+1+1)
  have hPoint (j) :
      ((N+1)*q) * (r j^(n+1) * w j) + (-q^(n+1+1)) * w j ≤
        N * (r j^(n+1+1) * w j) := by
    have h := mul_le_mul_of_nonneg_right
      (power_ratio_end_pointwise n (rate_bounds S hβ E j).1 hq) (sq_nonneg _ :
        0 ≤ w j)
    rw [pow_succ q (n+1)]
    change (q * (r j^(n+1) - q^(n+1))) * w j ≤
      (N * (r j^(n+1+1) - q * r j^(n+1))) * w j at h
    linarith only [h]
  have hSum := ((hA.mul_left ((N+1)*q)).add (hW.mul_left (-q^(n+1+1)))).tsum_le_tsum
    hPoint (hB.mul_left N)
  rw [Summable.tsum_add (hA.mul_left ((N+1)*q)) (hW.mul_left (-q^(n+1+1))),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at hSum
  have hNorm : (∑' j, w j) ≤ ‖v‖^2 := (physTransferOpL2_endpoint_parseval_split S hβ v).2.1
  have hZero := mul_le_mul_of_nonpos_left hNorm (neg_nonpos.mpr (pow_nonneg hq (n+1+1)))
  rw [← corr_succ_eq_spectral S hβ E v hv n,
    ← corr_succ_eq_spectral S hβ E v hv (n+1)] at hSum
  rw [← corr_zero S E v] at hZero
  have hWindow' := mul_le_mul_of_nonneg_left hWindow hq
  rw [pow_succ q (n+1)] at hSum hZero
  apply (mul_le_mul_iff_right₀ hN).mp
  linarith only [hSum, hZero, hWindow']

set_option maxHeartbeats 750000 in
private theorem spectral_tail (hv : ⟪psi0Phys S E, v⟫ = 0) :
    Summable (fun n : ℕ => corr S E v (n+1)) ∧
      (∑' n : ℕ, corr S E v (n+1)) =
        ∑' j, rate S hβ E j * weight S hβ v j / (1 - rate S hβ E j) := by
  let r := rate S hβ E
  let w := weight S hβ v
  let q := physEigenval S hβ 1 / E.r0
  have hw (j) : 0 ≤ w j := sq_nonneg _
  have hr (j) := rate_bounds S hβ E j
  have hq : q < 1 := firstRate_lt_one S hβ E
  have hsum (j) : HasSum (fun n : ℕ => r j ^ (n+1) * w j) (r j * w j / (1-r j)) := by
    have h := (hasSum_geometric_of_lt_one (hr j).1 ((hr j).2.trans_lt hq)).mul_right
      (r j * w j)
    rw [div_eq_mul_inv, mul_comm (r j * w j)]
    exact h.congr_fun fun n => by rw [pow_succ, mul_assoc]
  have hs : Summable (fun j => r j * w j / (1-r j)) := by
    refine ((summable_weight S hβ v).div_const (1-q)).of_nonneg_of_le
      (fun j => div_nonneg (mul_nonneg (hr j).1 (hw j)) (by linarith [(hr j).2])) (fun j => ?_)
    have hden : 0 < 1-q := sub_pos.mpr hq
    exact (div_le_div_of_nonneg_left (mul_nonneg (hr j).1 (hw j)) hden
      (sub_le_sub_left (hr j).2 _)).trans
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left (hw j) ((hr j).2.trans hq.le)) hden.le)
  let F : physPosIdx S hβ × ℕ → ℝ := fun jn => r jn.1 ^ (jn.2+1) * w jn.1
  have hF0 : 0 ≤ F := fun jn => mul_nonneg (pow_nonneg (hr jn.1).1 _) (hw jn.1)
  have hF : Summable F := (summable_prod_of_nonneg hF0).2
    ⟨fun j => (hsum j).summable, hs.congr fun j => (hsum j).tsum_eq.symm⟩
  have ht := (summable_prod_of_nonneg (f := fun p : ℕ × physPosIdx S hβ => F p.swap)
    (fun p => hF0 p.swap)).1 hF.prod_symm
  simp_rw [corr_succ_eq_spectral S hβ E v hv]
  refine ⟨ht.2, ?_⟩
  calc
    _ = ∑' j, ∑' n : ℕ, F (j,n) := hF.tsum_comm' (fun j => (hsum j).summable) ht.1
    _ = _ := tsum_congr fun j => (hsum j).tsum_eq

/-- The spectral resolvent correction to the zero-time variance. -/
def spectralCorrection : ℝ :=
  ∑' j, rate S hβ E j * weight S hβ v j / (1 - rate S hβ E j)

theorem susceptibility_eq_zero_add_spectral (hv : ⟪psi0Phys S E, v⟫ = 0) :
    Summable (corr S E v) ∧
      susceptibility S E v = ‖v‖ ^ 2 + spectralCorrection S hβ E v := by
  obtain ⟨hs, ht⟩ := spectral_tail S hβ E v hv
  have hall : Summable (corr S E v) := (summable_nat_add_iff 1).1 hs
  refine ⟨hall, ?_⟩
  rw [susceptibility, hall.tsum_eq_zero_add, corr_zero, ht]
  rfl

/-- Ratio induced by susceptibility weighting, with the zero eigenvalue
carrying its exact time-zero mass. -/
def harmonicRate : ℝ := spectralCorrection S hβ E v / susceptibility S E v

include hβ in
theorem susceptibility_pos (hv : ⟪psi0Phys S E, v⟫ = 0) (hn : v ≠ 0) :
    0 < susceptibility S E v := by
  rw [(susceptibility_eq_zero_add_spectral S hβ E v hv).2]
  have hc : 0 ≤ spectralCorrection S hβ E v := by
    refine tsum_nonneg fun j => div_nonneg
      (mul_nonneg (rate_bounds S hβ E j).1 (sq_nonneg _)) ?_
    have hlt := (rate_bounds S hβ E j).2.trans_lt (firstRate_lt_one S hβ E)
    linarith
  exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hn) _) hc

/-- Exact all-coupling identity for a nonzero centered physical vector. -/
theorem one_sub_harmonicRate (hv : ⟪psi0Phys S E, v⟫ = 0) (hn : v ≠ 0) :
    1 - harmonicRate S hβ E v = corr S E v 0 / susceptibility S E v := by
  rw [harmonicRate, corr_zero]
  have he := (susceptibility_eq_zero_add_spectral S hβ E v hv).2
  field_simp [(susceptibility_pos S hβ E v hv hn).ne']
  linarith

/-- A cap on the rates visible to a centered vector bounds each correlator moment. -/
theorem corr_le_of_visible_rate_cap (hv : ⟪psi0Phys S E, v⟫ = 0)
    {q : ℝ} (hq0 : 0 ≤ q) (hcap : ∀ j, 0 < weight S hβ v j → rate S hβ E j ≤ q)
    (n : ℕ) : corr S E v n ≤ q ^ n * ‖v‖ ^ 2 := by
  have hW := (physTransferOpL2_endpoint_parseval_split S hβ v).2.1
  cases n with
  | zero => simp [corr_zero]
  | succ n =>
      rw [corr_succ_eq_spectral S hβ E v hv]
      have hterm (j : physPosIdx S hβ) :
          rate S hβ E j ^ (n+1) * weight S hβ v j ≤ q^(n+1) * weight S hβ v j := by
        rcases (sq_nonneg ⟪physEigenvec S hβ j.val, v⟫).eq_or_lt with hz | hp
        · have hw : weight S hβ v j = 0 := hz.symm
          simp [hw]
        · exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (rate_bounds S hβ E j).1 (hcap j hp) _)
            (sq_nonneg _)
      have hs := (summable_weight S hβ v).mul_left (q^(n+1))
      have hg := hs.of_nonneg_of_le (fun j =>
        mul_nonneg (pow_nonneg (rate_bounds S hβ E j).1 _) (sq_nonneg _)) hterm
      exact (hg.tsum_le_tsum hterm hs).trans (by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left hW (pow_nonneg hq0 _))

/-- A mark with no visible ratio above `q` has susceptibility bounded
by its variance times the corresponding geometric sum. -/
theorem susceptibility_le_of_visible_cap (hv : ⟪psi0Phys S E, v⟫ = 0)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcap : ∀ j, 0 < weight S hβ v j → rate S hβ E j ≤ q) :
    susceptibility S E v ≤ ‖v‖ ^ 2 / (1-q) := by
  have hC := (susceptibility_eq_zero_add_spectral S hβ E v hv).1
  have hgeom := (summable_geometric_of_lt_one hq0 hq1).mul_right (‖v‖ ^ 2)
  calc
    susceptibility S E v ≤ ∑' n : ℕ, q^n * ‖v‖^2 := hC.tsum_le_tsum (corr_le_of_visible_rate_cap S hβ E v hv hq0 hcap) hgeom
    _ = _ := by rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv, mul_comm]

/-- A susceptibility too large for the proposed cap forces a mode
above that cap with positive overlap with the given physical vector. -/
theorem exists_visible_rate_gt_of_susceptibility (hv : ⟪psi0Phys S E, v⟫ = 0)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hχ : ‖v‖ ^ 2 / (1-q) < susceptibility S E v) :
    ∃ j, 0 < weight S hβ v j ∧ q < rate S hβ E j := by
  by_contra! hn
  exact hχ.not_ge (susceptibility_le_of_visible_cap S hβ E v hv hq0 hq1 hn)

/-- The susceptibility test for an actual bounded gauge-invariant spatial mark,
with vacuum centering provided by its physical marked vector. -/
theorem exists_visible_rate_gt_of_marked_susceptibility
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hχ : ‖centeredMark S E f hf‖ ^ 2 / (1-q) <
      susceptibility S E (centeredMark S E f hf)) :
    ∃ j, 0 < weight S hβ (centeredMark S E f hf) j ∧ q < rate S hβ E j :=
  exists_visible_rate_gt_of_susceptibility S hβ E _ (centeredMark_orth S E f hf) hq0 hq1 hχ

/-- Any finite set of exact connected moments already suffices when its sum
exceeds the threshold. Omitted moments are nonnegative. -/
theorem exists_visible_rate_gt_of_finite_marked_sum
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (times : Finset ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hread : ‖centeredMark S E f hf‖ ^ 2 / (1-q) <
      ∑ n ∈ times, corr S E (centeredMark S E f hf) n) :
    ∃ j, 0 < weight S hβ (centeredMark S E f hf) j ∧ q < rate S hβ E j := by
  let x := centeredMark S E f hf
  have hx := centeredMark_orth S E f hf
  have hs := (susceptibility_eq_zero_add_spectral S hβ E x hx).1
  have hnonneg (n : ℕ) : 0 ≤ corr S E x n := by
    cases n with
    | zero => rw [corr_zero]; positivity
    | succ n =>
        rw [corr_succ_eq_spectral S hβ E x hx]
        exact tsum_nonneg fun j =>
          mul_nonneg (pow_nonneg (rate_bounds S hβ E j).1 _) (sq_nonneg _)
  exact exists_visible_rate_gt_of_marked_susceptibility S hβ E f hf hq0 hq1
    (hread.trans_le (hs.sum_le_tsum times fun n _ => hnonneg n))

private def softRateBand (a : ℕ) (q : ℝ) (kernel : ℝ → ℝ) : ℝ :=
  ∑' j, if q ≤ rate S hβ E j then
    kernel (rate S hβ E j) * (rate S hβ E j ^ a * weight S hβ v j) else 0

private theorem softRateBand_nonneg (a : ℕ) (q : ℝ) (kernel : ℝ → ℝ)
    (hKernel : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ kernel r) :
    0 ≤ softRateBand S hβ E v a q kernel := by
  apply tsum_nonneg
  intro j
  have hr := rate_bounds S hβ E j
  have hr₁ := hr.2.trans (firstRate_lt_one S hβ E).le
  split_ifs
  · exact mul_nonneg (hKernel _ ⟨hr.1, hr₁⟩)
      (mul_nonneg (pow_nonneg hr.1 _) (sq_nonneg _))
  · exact le_rfl

private theorem softRateBand_mul_pow_le_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a) (n : ℕ)
    {q cap : ℝ} (hq : 0 ≤ q) (hcap : 0 ≤ cap) (kernel : ℝ → ℝ)
    (hKernel : ∀ r ∈ Set.Icc q 1, 0 ≤ kernel r ∧ kernel r ≤ cap) :
    q ^ n * softRateBand S hβ E v a q kernel ≤ cap * corr S E v (a + n) := by
  let r := rate S hβ E
  let w := weight S hβ v
  let g := fun j => if q ≤ r j then kernel (r j) * (r j ^ a * w j) else 0
  have hr (j) : 0 ≤ r j ∧ r j ≤ 1 := by
    have h := rate_bounds S hβ E j
    exact ⟨h.1, h.2.trans (firstRate_lt_one S hβ E).le⟩
  have hw (j) : 0 ≤ w j := sq_nonneg _
  have hg (j) : 0 ≤ g j ∧ g j ≤ cap * w j := by
    dsimp [g]
    split_ifs with hj
    · have hjk := hKernel (r j) ⟨hj, (hr j).2⟩
      constructor
      · exact mul_nonneg hjk.1 (mul_nonneg (pow_nonneg (hr j).1 _) (hw j))
      · calc
          _ ≤ cap * (r j ^ a * w j) := mul_le_mul_of_nonneg_right hjk.2
            (mul_nonneg (pow_nonneg (hr j).1 _) (hw j))
          _ ≤ cap * w j := mul_le_mul_of_nonneg_left (by
            simpa only [one_mul] using
              mul_le_mul_of_nonneg_right (pow_le_one₀ (hr j).1 (hr j).2) (hw j)) hcap
    · exact ⟨le_rfl, mul_nonneg hcap (hw j)⟩
  have hgSum := ((summable_weight S hβ v).mul_left cap).of_nonneg_of_le
    (fun j => (hg j).1) (fun j => (hg j).2)
  have hmSum := (summable_weight S hβ v).of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (hr j).1 (a + n)) (hw j))
    (fun j => by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (hr j).1 (hr j).2) (hw j))
  have hPoint (j) : q ^ n * g j ≤ cap * (r j ^ (a + n) * w j) := by
    dsimp [g]
    split_ifs with hj
    · have hjk := hKernel (r j) ⟨hj, (hr j).2⟩
      calc
        _ ≤ r j ^ n * (kernel (r j) * (r j ^ a * w j)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hj _)
            (mul_nonneg hjk.1 (mul_nonneg (pow_nonneg (hr j).1 _) (hw j)))
        _ = kernel (r j) * (r j ^ (a + n) * w j) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hjk.2
          (mul_nonneg (pow_nonneg (hr j).1 _) (hw j))
    · simpa only [mul_zero] using mul_nonneg hcap
        (mul_nonneg (pow_nonneg (hr j).1 (a + n)) (hw j))
  have hSum := (hgSum.mul_left (q ^ n)).tsum_le_tsum hPoint (hmSum.mul_left cap)
  rw [tsum_mul_left, tsum_mul_left] at hSum
  have hIndex : a + n - 1 + 1 = a + n := by omega
  have hCorr := corr_succ_eq_spectral S hβ E v hv (a + n - 1)
  rw [hIndex] at hCorr
  rw [hCorr]
  exact hSum

/-- Reference-lag dissipation of the canonical modes with normalized transfer
ratio at least `q`. For unit lattice time, `q = exp(-u)` is the energy cutoff. -/
def softRateBandDissip (a s : ℕ) (q : ℝ) : ℝ :=
  softRateBand S hβ E v a q (fun r => 1 - r ^ s)

theorem softRateBandDissip_nonneg (a s : ℕ) (q : ℝ) :
    0 ≤ softRateBandDissip S hβ E v a s q :=
  softRateBand_nonneg S hβ E v a q _ (fun _ hr =>
    sub_nonneg.mpr (pow_le_one₀ hr.1 hr.2))

/-- A single positive-lag canonical transfer moment bounds the soft-mode
dissipation, using the eigenvalues and overlaps already defining that moment. -/
theorem softRateBandDissip_mul_pow_le_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a) (s n : ℕ)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    q ^ n * softRateBandDissip S hβ E v a s q ≤
      (1 - q ^ s) * corr S E v (a + n) :=
  softRateBand_mul_pow_le_corr S hβ E v hv ha n hq₀ (sub_nonneg.mpr (pow_le_one₀ hq₀ hq₁))
    (fun r => 1 - r ^ s) (fun _ hr =>
      ⟨sub_nonneg.mpr (pow_le_one₀ (hq₀.trans hr.1) hr.2),
       sub_le_sub_left (pow_le_pow_left₀ hq₀ hr.1 _) _⟩)

/-- The squared overlaps in the positive-lag reference packet for all rates
at or above `q`. The factors `r ^ a` propagate the mark to the reference lag. -/
def softRateBandOverlap (a : ℕ) (q : ℝ) : ℝ :=
  softRateBand S hβ E v a q (fun _ => 1)

theorem softRateBandOverlap_nonneg (a : ℕ) (q : ℝ) :
    0 ≤ softRateBandOverlap S hβ E v a q :=
  softRateBand_nonneg S hβ E v a q _ (fun _ _ => zero_le_one)

/-- The absolute correlator bounds the low-energy squared overlap with
no dissipative factor that would vanish near zero energy. -/
theorem softRateBandOverlap_mul_pow_le_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a) (n : ℕ)
    {q : ℝ} (hq : 0 ≤ q) :
    q ^ n * softRateBandOverlap S hβ E v a q ≤ corr S E v (a + n) := by
  simpa only [softRateBandOverlap, one_mul] using
    softRateBand_mul_pow_le_corr S hβ E v hv ha n hq
    zero_le_one (fun _ => 1) (fun _ _ => ⟨zero_le_one, le_rfl⟩)

/-- A shifted square majorizes the soft-rate indicator. Three canonical
correlators supply its expectation, including the negative middle coefficient. -/
theorem shifted_square_mul_softRateBandOverlap_le_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a) (n : ℕ)
    {q c : ℝ} (hq : 0 ≤ q) (hc : c ≤ q ^ n) :
    (q ^ n - c) ^ 2 * softRateBandOverlap S hβ E v a q ≤
      corr S E v (a + n + n) - 2 * c * corr S E v (a + n) + c ^ 2 * corr S E v a := by
  let r := rate S hβ E
  let w := weight S hβ v
  let m := fun (k : ℕ) j => r j ^ k * w j
  let band := fun j => if q ≤ r j then m a j else 0
  let square := fun j => m (a + n + n) j - 2 * c * m (a + n) j + c ^ 2 * m a j
  have hm₀ (k : ℕ) (j : physPosIdx S hβ) : 0 ≤ m k j :=
    mul_nonneg (pow_nonneg (rate_bounds S hβ E j).1 _) (sq_nonneg _)
  have hmSum (k : ℕ) : Summable (m k) := (summable_weight S hβ v).of_nonneg_of_le (hm₀ k)
    (fun j => by
      have hr := rate_bounds S hβ E j
      simpa only [m, r, w, weight, one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) hr.1
          (hr.2.trans (firstRate_lt_one S hβ E).le)) (sq_nonneg ⟪physEigenvec S hβ j.val, v⟫))
  have hbSum : Summable band := (hmSum a).of_nonneg_of_le
    (fun j => by dsimp [band]; split_ifs <;> first | exact hm₀ a j | exact le_rfl)
    (fun j => by dsimp [band]; split_ifs <;> first | exact hm₀ a j | exact le_rfl)
  have hSquare (j : physPosIdx S hβ) : square j = (r j ^ n - c) ^ 2 * m a j := by
    dsimp [square, m]
    rw [pow_add, pow_add]
    ring
  have hPoint (j : physPosIdx S hβ) : (q ^ n - c) ^ 2 * band j ≤ square j := by
    rw [hSquare]
    dsimp only [band]
    split_ifs with hj
    · have hPow : q ^ n - c ≤ r j ^ n - c :=
        sub_le_sub_right (pow_le_pow_left₀ hq hj _) c
      have hSq := pow_le_pow_left₀ (sub_nonneg.mpr hc) hPow 2
      exact mul_le_mul_of_nonneg_right hSq (hm₀ a j)
    · simp only [mul_zero]
      exact mul_nonneg (sq_nonneg _) (hm₀ a j)
  have hSub := (hmSum (a + n + n)).sub ((hmSum (a + n)).mul_left (2 * c))
  have hSqSum : Summable square := hSub.add ((hmSum a).mul_left (c ^ 2))
  have hCorr (k : ℕ) (hk : 1 ≤ k) : (∑' j, m k j) = corr S E v k := by
    have heq := corr_succ_eq_spectral S hβ E v hv (k - 1)
    rw [show k - 1 + 1 = k by omega] at heq
    exact heq.symm
  have hSum := (hbSum.mul_left ((q ^ n - c) ^ 2)).tsum_le_tsum hPoint hSqSum
  change (∑' j, (q ^ n - c) ^ 2 * band j) ≤
    (∑' j, ((m (a + n + n) j - 2 * c * m (a + n) j) + c ^ 2 * m a j)) at hSum
  rw [tsum_mul_left, hSub.tsum_add ((hmSum a).mul_left (c ^ 2)),
    (hmSum (a + n + n)).tsum_sub ((hmSum (a + n)).mul_left (2 * c)),
    tsum_mul_left, tsum_mul_left, hCorr _ (by omega), hCorr _ (by omega), hCorr _ ha] at hSum
  simpa only [softRateBandOverlap, softRateBand, one_mul] using hSum

/-- A polynomial upper bound on the soft-rate indicator can be integrated
using finitely many canonical transfer moments. The coefficient signs are
unrestricted. -/
theorem softRateBandOverlap_le_polynomial_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a) (q : ℝ)
    (lags : Finset ℕ) (coeff : ℕ → ℝ)
    (hNonneg : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ∑ k ∈ lags, coeff k * r ^ k)
    (hAbove : ∀ r ∈ Set.Icc (0 : ℝ) 1, q ≤ r → 1 ≤ ∑ k ∈ lags, coeff k * r ^ k) :
    softRateBandOverlap S hβ E v a q ≤ ∑ k ∈ lags, coeff k * corr S E v (a + k) := by
  let r := rate S hβ E
  let w := weight S hβ v
  let moment := fun (k : ℕ) j => r j ^ k * w j
  let band := fun j => if q ≤ r j then moment a j else 0
  let term := fun (k : ℕ) j => coeff k * moment (a + k) j
  have hr (j) : r j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(rate_bounds S hβ E j).1, (rate_bounds S hβ E j).2.trans (firstRate_lt_one S hβ E).le⟩
  have hm₀ (k : ℕ) (j : physPosIdx S hβ) : 0 ≤ moment k j :=
    mul_nonneg (pow_nonneg (hr j).1 _) (sq_nonneg _)
  have hmSum (k : ℕ) : Summable (moment k) :=
    (summable_weight S hβ v).of_nonneg_of_le (hm₀ k) (fun j => by
      simpa only [moment, one_mul] using
        mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) (hr j).1 (hr j).2)
          (show 0 ≤ w j from sq_nonneg _))
  have hbSum : Summable band := (hmSum a).of_nonneg_of_le
    (fun j => by dsimp [band]; split_ifs <;> first | exact hm₀ a j | exact le_rfl)
    (fun j => by dsimp [band]; split_ifs <;> first | exact hm₀ a j | exact le_rfl)
  have htSum (k : ℕ) : Summable (term k) := (hmSum (a + k)).mul_left (coeff k)
  have hSum (indices : Finset ℕ) : Summable (fun j => ∑ k ∈ indices, term k j) := by
    induction indices using Finset.induction_on with
    | empty => simp
    | @insert k rest hk ih =>
        simpa only [Finset.sum_insert hk] using (htSum k).add ih
  have hPoint (j : physPosIdx S hβ) : band j ≤ ∑ k ∈ lags, term k j := by
    have hEq : (∑ k ∈ lags, term k j) = (∑ k ∈ lags, coeff k * r j ^ k) * moment a j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp [term, moment]
      rw [pow_add]
      ring
    rw [hEq]
    dsimp [band]
    split_ifs with hj
    · simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hAbove (r j) (hr j) hj) (hm₀ a j)
    · exact mul_nonneg (hNonneg (r j) (hr j)) (hm₀ a j)
  calc
    softRateBandOverlap S hβ E v a q = ∑' j, band j := by
      simp only [softRateBandOverlap, softRateBand, one_mul, band, moment, r, w]
    _ ≤ ∑' j, ∑ k ∈ lags, term k j := hbSum.tsum_le_tsum hPoint (hSum lags)
    _ = ∑ k ∈ lags, coeff k * corr S E v (a + k) := by
      rw [Summable.tsum_finsetSum (fun k _ => htSum k)]
      apply Finset.sum_congr rfl
      intro k hk
      have hm := corr_succ_eq_spectral S hβ E v hv (a + k - 1)
      rw [show a + k - 1 + 1 = a + k by omega] at hm
      dsimp only [term]
      rw [tsum_mul_left, hm]

/-- A finite list of soft modes carries at most the whole soft-band overlap. -/
theorem finite_modes_overlap_le_softRateBandOverlap
    (a : ℕ) (q : ℝ) (modes : Finset (physPosIdx S hβ))
    (hModes : ∀ j ∈ modes, q ≤ rate S hβ E j) :
    (∑ j ∈ modes, rate S hβ E j ^ a * weight S hβ v j) ≤
      softRateBandOverlap S hβ E v a q := by
  let term := fun j : physPosIdx S hβ => rate S hβ E j ^ a * weight S hβ v j
  let band := fun j => if q ≤ rate S hβ E j then term j else 0
  have hterm₀ (j) : 0 ≤ term j :=
    mul_nonneg (pow_nonneg (rate_bounds S hβ E j).1 a) (sq_nonneg _)
  have hterm₁ (j) : term j ≤ weight S hβ v j := by
    have hr := rate_bounds S hβ E j
    simpa only [term, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := a) hr.1
        (hr.2.trans (firstRate_lt_one S hβ E).le))
        (show 0 ≤ weight S hβ v j from sq_nonneg _)
  have hb₀ (j) : 0 ≤ band j := by
    dsimp [band]
    split_ifs <;> first | exact hterm₀ j | exact le_rfl
  have hbSum : Summable band := (summable_weight S hβ v).of_nonneg_of_le hb₀ fun j => by
    dsimp [band]
    split_ifs <;> first | exact hterm₁ j | exact sq_nonneg _
  calc
    _ = ∑ j ∈ modes, band j := Finset.sum_congr rfl fun j hj => (if_pos (hModes j hj)).symm
    _ ≤ ∑' j, band j := hbSum.sum_le_tsum modes fun j _ => hb₀ j
    _ = _ := by simp only [softRateBandOverlap, softRateBand, one_mul, band, term]

/-- A family of marks with a lower bound on its summed normalized overlap
per soft mode turns per-mark upper bounds into a mode count. Each reference
normalization is the positive-lag correlator of that same mark. -/
theorem card_mul_visibility_le_sum_soft_overlap_bounds
    {ι : Type*} (marks : Finset ι) (state : ι → physSubspace S)
    (a : ℕ) (q visibility : ℝ) (modes : Finset (physPosIdx S hβ))
    (upper : ι → ℝ)
    (hNorm : ∀ i ∈ marks, 0 < corr S E (state i) a)
    (hUpper : ∀ i ∈ marks, softRateBandOverlap S hβ E (state i) a q /
      corr S E (state i) a ≤ upper i)
    (hModes : ∀ j ∈ modes, q ≤ rate S hβ E j)
    (hVisible : ∀ j ∈ modes, visibility ≤
      ∑ i ∈ marks, (rate S hβ E j ^ a * weight S hβ (state i) j) / corr S E (state i) a) :
    (modes.card : ℝ) * visibility ≤ ∑ i ∈ marks, upper i := by
  calc
    _ = ∑ j ∈ modes, visibility := by simp
    _ ≤ ∑ j ∈ modes, ∑ i ∈ marks,
        (rate S hβ E j ^ a * weight S hβ (state i) j) / corr S E (state i) a :=
      Finset.sum_le_sum hVisible
    _ = ∑ i ∈ marks, ∑ j ∈ modes,
        (rate S hβ E j ^ a * weight S hβ (state i) j) / corr S E (state i) a := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_div]
      exact (div_le_div_of_nonneg_right
        (finite_modes_overlap_le_softRateBandOverlap S hβ E (state i) a q modes hModes)
        (hNorm i hi).le).trans (hUpper i hi)

/-- If the measured upper caps sum to less than a mode's coverage floor,
that mode has transfer rate strictly below the tested soft threshold. -/
theorem rate_lt_of_summed_soft_overlap_bounds
    {ι : Type*} (marks : Finset ι) (state : ι → physSubspace S)
    (a : ℕ) (q visibility : ℝ) (j : physPosIdx S hβ) (upper : ι → ℝ)
    (hNorm : ∀ i ∈ marks, 0 < corr S E (state i) a)
    (hUpper : ∀ i ∈ marks, softRateBandOverlap S hβ E (state i) a q /
      corr S E (state i) a ≤ upper i)
    (hVisible : visibility ≤
      ∑ i ∈ marks, (rate S hβ E j ^ a * weight S hβ (state i) j) / corr S E (state i) a)
    (hGap : (∑ i ∈ marks, upper i) < visibility) : rate S hβ E j < q := by
  by_contra! hRate
  have hcount := card_mul_visibility_le_sum_soft_overlap_bounds S hβ E marks state
    a q visibility {j} upper hNorm hUpper
    (by simpa using hRate) (by simpa using hVisible)
  exact (not_le_of_gt hGap) (by simpa using hcount)

/-- A frame lower bound on the raw squared overlaps and an upper bound on
the mark normalizers can replace the per-mode normalized coverage premise. -/
theorem rate_lt_of_frame_and_summed_soft_overlap_bounds
    {ι : Type*} (marks : Finset ι) (state : ι → physSubspace S)
    (a : ℕ) {q frame cap : ℝ} (hq : 0 ≤ q) (hcap : 0 < cap)
    (j : physPosIdx S hβ) (upper : ι → ℝ)
    (hNorm : ∀ i ∈ marks, 0 < corr S E (state i) a ∧ corr S E (state i) a ≤ cap)
    (hUpper : ∀ i ∈ marks, softRateBandOverlap S hβ E (state i) a q /
      corr S E (state i) a ≤ upper i)
    (hFrame : frame ≤ ∑ i ∈ marks, weight S hβ (state i) j)
    (hGap : (∑ i ∈ marks, upper i) < q ^ a * frame / cap) : rate S hβ E j < q := by
  by_contra! hRate
  have hVisible : q ^ a * frame / cap ≤
      ∑ i ∈ marks, (rate S hβ E j ^ a * weight S hβ (state i) j) / corr S E (state i) a := by
    calc
      _ ≤ q ^ a * (∑ i ∈ marks, weight S hβ (state i) j) / cap :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFrame (pow_nonneg hq a)) hcap.le
      _ = ∑ i ∈ marks, (q ^ a * weight S hβ (state i) j) / cap := by
        rw [Finset.mul_sum, Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hRate a) (sq_nonneg _)) hcap.le).trans
          (div_le_div_of_nonneg_left
            (mul_nonneg (pow_nonneg (hq.trans hRate) a) (sq_nonneg _))
            (hNorm i hi).1 (hNorm i hi).2)
  exact (not_lt_of_ge hRate) (rate_lt_of_summed_soft_overlap_bounds S hβ E marks state
    a q (q ^ a * frame / cap) j upper (fun i hi => (hNorm i hi).1) hUpper hVisible hGap)

/-- A geometric upper envelope on arbitrarily late canonical correlators
kills the entire reference overlap in any strictly slower-decaying band. -/
theorem softRateBandOverlap_eq_zero_of_frequently_corr_le_geom
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a)
    {b q C : ℝ} (hb : 0 ≤ b) (hbq : b < q)
    (hLate : ∃ᶠ n : ℕ in atTop, corr S E v (a + n) ≤ C * b ^ n) :
    softRateBandOverlap S hβ E v a q = 0 := by
  have hq := hb.trans_lt hbq
  have hLimit : Tendsto (fun n : ℕ => C * (b / q) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hq.le)
        ((div_lt_one hq).2 hbq)).const_mul C
  refine le_antisymm ?_ (softRateBandOverlap_nonneg S hβ E v a q)
  by_contra! hPos
  obtain ⟨n, hn, hSmall⟩ :=
    (hLate.and_eventually (hLimit.eventually (gt_mem_nhds hPos))).exists
  have hBound := (softRateBandOverlap_mul_pow_le_corr S hβ E v hv ha n hq.le).trans hn
  have hDiv := (le_div_iff₀ (pow_pos hq n)).2 (by simpa only [mul_comm (q ^ n)] using hBound)
  rw [mul_div_assoc, ← div_pow] at hDiv
  exact hSmall.not_ge hDiv

/-- Every mode with positive overlap lies below the geometric envelope rate.
No uniform positive lower bound on its overlap is required. -/
theorem rate_le_of_frequently_corr_le_geom
    (hv : ⟪psi0Phys S E, v⟫ = 0) {a : ℕ} (ha : 1 ≤ a) {b C : ℝ} (hb : 0 ≤ b)
    (hLate : ∃ᶠ n : ℕ in atTop, corr S E v (a + n) ≤ C * b ^ n)
    (j : physPosIdx S hβ) (hWeight : 0 < weight S hβ v j) :
    rate S hβ E j ≤ b := by
  by_contra! hj
  have hZero := softRateBandOverlap_eq_zero_of_frequently_corr_le_geom S hβ E v hv ha hb hj hLate
  have hTerm := finite_modes_overlap_le_softRateBandOverlap S hβ E v a
    (rate S hβ E j) {j} (by simp)
  rw [hZero, Finset.sum_singleton] at hTerm
  exact (not_le_of_gt (mul_pos (pow_pos (hb.trans_lt hj) a) hWeight)) hTerm

/-- Cofinal envelopes with a shared rate and individual prefactors on a dense
set of centered states bound every positive excitation rate in the box. -/
theorem all_rates_le_of_dense_cofinal_corr_envelopes
    (D : Set (physSubspace S)) {a : ℕ} (ha : 1 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    (hCenter : ∀ x ∈ D, ⟪psi0Phys S E, x⟫ = 0)
    (hDense : ∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 → x ∈ closure D)
    (hLate : ∀ x ∈ D, ∃ C : ℝ,
      ∃ᶠ n : ℕ in atTop, corr S E x (a + n) ≤ C * b ^ n) :
    ∀ j : physPosIdx S hβ, rate S hβ E j ≤ b := by
  intro j
  by_cases hj0 : j.val = 0
  · simpa only [rate, if_pos hj0] using hb
  by_contra! hj
  let e := physEigenvec S hβ j.val
  let j₀ := physZeroIdx S hβ E
  have ho := (physTransferOpL2_spectral S hβ).2.2.2.2.1
  have hZeroEig : physTransferOpL2 S β (physEigenvec S hβ 0) =
      E.r0 • physEigenvec S hβ 0 := by
    rw [(physTransferOpL2_spectral S hβ).2.2.2.1 0,
      (physEigenval_zero_eq_r0 S hβ E).1]
  have hZero := physTransferOpL2_r0_eigenspace_simple S hβ E _ hZeroEig
  let c := ⟪psi0Phys S E, physEigenvec S hβ 0⟫
  change physEigenvec S hβ 0 = c • psi0Phys S E at hZero
  have hNorm := ho.1 j₀
  change ‖physEigenvec S hβ 0‖ = 1 at hNorm
  have hc : c ≠ 0 := by
    intro hz
    rw [hZero, hz, zero_smul, norm_zero] at hNorm
    norm_num at hNorm
  have hne : j₀ ≠ j := fun h => hj0 (congrArg Subtype.val h).symm
  have hInner := ho.2 hne
  change ⟪physEigenvec S hβ 0, e⟫ = 0 at hInner
  rw [hZero, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
    ← Submodule.coe_inner, mul_eq_zero] at hInner
  have heCenter : ⟪psi0Phys S E, e⟫ = 0 := hInner.resolve_left hc
  have hClosed : IsClosed {x : physSubspace S | ⟪e, x⟫ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hSub : D ⊆ {x : physSubspace S | ⟪e, x⟫ = 0} := by
    intro x hx
    obtain ⟨C, hC⟩ := hLate x hx
    change ⟪e, x⟫ = 0
    by_contra hne
    have hw : 0 < weight S hβ x j := by
      change 0 < ⟪e, x⟫ ^ 2
      exact sq_pos_of_ne_zero hne
    exact (not_le_of_gt hj)
      (rate_le_of_frequently_corr_le_geom S hβ E x (hCenter x hx) ha hb hC j hw)
  have heZero : ⟪e, e⟫ = 0 := closure_minimal hSub hClosed (hDense e heCenter)
  rw [real_inner_self_eq_norm_sq, show ‖e‖ = 1 from ho.1 j] at heZero
  norm_num at heZero

/-- The fixed-box best excited transfer eigenvalue obeys the same bound.
Zero eigenvalues need no coverage or decay test. -/
theorem first_excited_ratio_le_of_dense_cofinal_corr_envelopes
    (D : Set (physSubspace S)) {a : ℕ} (ha : 1 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    (hCenter : ∀ x ∈ D, ⟪psi0Phys S E, x⟫ = 0)
    (hDense : ∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 → x ∈ closure D)
    (hLate : ∀ x ∈ D, ∃ C : ℝ,
      ∃ᶠ n : ℕ in atTop, corr S E x (a + n) ≤ C * b ^ n) :
    physEigenval S hβ 1 / E.r0 ≤ b := by
  rcases ((physTransferOpL2_spectral S hβ).1 1).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_div]
    exact hb
  · let j : physPosIdx S hβ := ⟨1, hpos⟩
    have hj := all_rates_le_of_dense_cofinal_corr_envelopes S hβ E D ha hb
      hCenter hDense hLate j
    simpa only [rate, show j.val = 1 from rfl, Nat.one_ne_zero, if_false] using hj

/-- A single centered probe with a nonzero overlap on the first
excited eigenspace bounds its rate through a cofinal upper envelope.
The zero-rate case needs no visibility assumption. -/
theorem first_excited_ratio_le_of_visible_cofinal_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0)
    (hVisible : 0 < physEigenval S hβ 1 → ⟪physEigenvec S hβ 1, v⟫ ≠ 0)
    {a : ℕ} (ha : 1 ≤ a) {b C : ℝ} (hb : 0 ≤ b)
    (hLate : ∃ᶠ n : ℕ in atTop, corr S E v (a+n) ≤ C * b^n) :
    physEigenval S hβ 1 / E.r0 ≤ b := by
  rcases ((physTransferOpL2_spectral S hβ).1 1).eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_div] using hb
  · let j : physPosIdx S hβ := ⟨1, hpos⟩
    have hw : 0 < weight S hβ v j := sq_pos_of_ne_zero (hVisible hpos)
    have h := rate_le_of_frequently_corr_le_geom S hβ E v hv ha hb hLate j hw
    simpa only [rate, show j.val = 1 from rfl, Nat.one_ne_zero, if_false] using h

include hβ in
/-- Dense cofinal readouts give the standard all-lag Wilson correlator
bound with the canonical squared-norm prefactor. -/
theorem corr_le_of_dense_cofinal_corr_envelopes
    (D : Set (physSubspace S)) {a : ℕ} (ha : 1 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    (hCenter : ∀ x ∈ D, ⟪psi0Phys S E, x⟫ = 0)
    (hDense : ∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 → x ∈ closure D)
    (hLate : ∀ x ∈ D, ∃ C : ℝ,
      ∃ᶠ n : ℕ in atTop, corr S E x (a + n) ≤ C * b ^ n)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (n : ℕ) : corr S E v n ≤ b ^ n * ‖v‖ ^ 2 :=
  corr_le_of_visible_rate_cap S hβ E v hv hb
    (fun j _ => all_rates_le_of_dense_cofinal_corr_envelopes S hβ E D ha hb
      hCenter hDense hLate j) n

/-- A first moment is bounded by the leading normalized rate times the
canonical variance of the same centered probe. -/
theorem first_corr_le_first_excited_ratio_mul_norm_sq
    (hv : ⟪psi0Phys S E, v⟫ = 0) :
    corr S E v 1 ≤ (physEigenval S hβ 1 / E.r0) * ‖v‖^2 := by
  have h := corr_le_of_visible_rate_cap S hβ E v hv
    (div_nonneg ((physTransferOpL2_spectral S hβ).1 1) E.r0_pos.le)
    (fun j _ => (rate_bounds S hβ E j).2) 1
  simpa only [pow_one] using h

/-- The first moment of a unit centered probe is no greater than the
first excited normalized transfer rate. -/
theorem first_corr_le_first_excited_ratio
    (hv : ⟪psi0Phys S E, v⟫ = 0) (hNorm : ‖v‖ = 1) :
    corr S E v 1 ≤ physEigenval S hβ 1 / E.r0 := by
  simpa only [hNorm, one_pow, mul_one] using
    first_corr_le_first_excited_ratio_mul_norm_sq S hβ E v hv

/-- A cap on the first excited rate yields the normalized transfer
contraction on every centered state. -/
theorem transfer_norm_le_of_first_excited_ratio
    {b : ℝ} (hb : 0 ≤ b) (hRate : physEigenval S hβ 1 / E.r0 ≤ b)
    (hv : ⟪psi0Phys S E, v⟫ = 0) : ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hBound := corr_le_of_visible_rate_cap S hβ E v hv hb
    (fun j _ => (rate_bounds S hβ E j).2.trans hRate) 2
  have hEq : corr S E v 2 = (E.r0⁻¹)^2 * ‖physTransferOpL2 S β v‖ ^ 2 := by
    rw [corr, pow_two (physTransferOpL2 S β)]
    change (E.r0⁻¹)^2 * ⟪v, physTransferOpL2 S β (physTransferOpL2 S β v)⟫ = _
    rw [← physTransferOpL2_selfAdjoint S β v (physTransferOpL2 S β v), real_inner_self_eq_norm_sq]
  rw [div_eq_mul_inv, mul_comm ‖physTransferOpL2 S β v‖]
  apply le_of_sq_le_sq _ (mul_nonneg hb (norm_nonneg _))
  simpa only [mul_pow, ← hEq] using hBound

private theorem first_rate_pow_mul_weight_le_corr
    (hv : ⟪psi0Phys S E, v⟫ = 0) (hpos : 0 < physEigenval S hβ 1) (n : ℕ) :
    (physEigenval S hβ 1 / E.r0)^(n+1) * ⟪physEigenvec S hβ 1, v⟫^2 ≤
      corr S E v (n+1) := by
  let j : physPosIdx S hβ := ⟨1, hpos⟩
  have hSingle := (summable_rate_moment S hβ E v (n+1)).sum_le_tsum {j}
    (fun i _ => mul_nonneg (pow_nonneg (rate_bounds S hβ E i).1 _) (sq_nonneg _))
  rw [Finset.sum_singleton] at hSingle
  change rate S hβ E j ^ (n+1) * weight S hβ v j ≤
    ∑' i, rate S hβ E i ^ (n+1) * weight S hβ v i at hSingle
  rw [← corr_succ_eq_spectral S hβ E v hv n] at hSingle
  have hj : rate S hβ E j = physEigenval S hβ 1 / E.r0 := by
    simp only [rate, show j.val = 1 from rfl, Nat.one_ne_zero, if_false]
  rw [hj] at hSingle
  exact hSingle

/-- A finite positive-lag readout bounds the full centered transfer
contraction when the probe's first excited overlap has a positive lower
bound. The other spectral weights contribute nonnegatively. -/
theorem transfer_norm_le_of_finite_corr_and_leading_overlap
    (probe : physSubspace S) (hProbe : ⟪psi0Phys S E, probe⟫ = 0)
    {η b : ℝ} (hη : 0 < η) (hb : 0 ≤ b)
    (hOverlap : 0 < physEigenval S hβ 1 → η ≤ ⟪physEigenvec S hβ 1, probe⟫^2)
    (n : ℕ) (hRead : corr S E probe (n+1) ≤ η * b^(n+1))
    (hv : ⟪psi0Phys S E, v⟫ = 0) : ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  apply transfer_norm_le_of_first_excited_ratio S hβ E v hb _ hv
  rcases ((physTransferOpL2_spectral S hβ).1 1).eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_div] using hb
  · have hSingle := first_rate_pow_mul_weight_le_corr S hβ E probe hProbe hpos n
    have hLead : η * (physEigenval S hβ 1 / E.r0)^(n+1) ≤ corr S E probe (n+1) := by
      rw [mul_comm η]
      exact (mul_le_mul_of_nonneg_left (hOverlap hpos) (pow_nonneg
        (div_nonneg hpos.le E.r0_pos.le) _)).trans hSingle
    apply (pow_le_pow_iff_left₀ (div_nonneg hpos.le E.r0_pos.le) hb (Nat.succ_ne_zero n)).mp
    exact (mul_le_mul_iff_right₀ hη).mp (hLead.trans hRead)

/-- A first-moment lower bound above a certified second-excitation cap
gives a quantitative overlap with the indexed first eigenvector. -/
theorem leading_overlap_of_first_corr_and_second_ratio
    (hv : ⟪psi0Phys S E, v⟫ = 0) (hNorm : ‖v‖ = 1)
    (hpos : 0 < physEigenval S hβ 1)
    {c d η : ℝ} (hc : 0 ≤ c) (hcd : c < d)
    (hFirstCap : physEigenval S hβ 1 / E.r0 ≤ d)
    (hSecond : physEigenval S hβ 2 / E.r0 ≤ c)
    (hEarly : c + (d-c)*η ≤ corr S E v 1) :
    η ≤ ⟪physEigenvec S hβ 1, v⟫^2 := by
  let j : physPosIdx S hβ := ⟨1, hpos⟩
  let r := rate S hβ E
  let w := weight S hβ v
  let wOne := fun i : physPosIdx S hβ => if i = j then w i else 0
  have hw (i : physPosIdx S hβ) : 0 ≤ w i := sq_nonneg _
  have hwSum := summable_weight S hβ v
  have hOne : Summable wOne := by
    refine hwSum.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
    · dsimp only [wOne]
      split_ifs
      · exact hw i
      · exact le_rfl
    · dsimp only [wOne]
      split_ifs
      · exact le_rfl
      · exact hw i
  have hOther (i : physPosIdx S hβ) (hi : i ≠ j) : r i ≤ c := by
    by_cases hzero : i.val = 0
    · simpa only [r, rate, if_pos hzero] using hc
    · have hne : i.val ≠ 1 := fun hh => hi (Subtype.ext hh)
      have hmono := (physTransferOpL2_spectral S hβ).2.2.1
        (show 2 ≤ i.val by omega)
      exact (by
        simpa only [r, rate, if_neg hzero] using
          div_le_div_of_nonneg_right hmono E.r0_pos.le :
            r i ≤ physEigenval S hβ 2 / E.r0).trans hSecond
  have hPoint (i : physPosIdx S hβ) :
      r i * w i ≤ c * w i + (d-c) * wOne i := by
    by_cases hi : i = j
    · rw [show wOne i = w i by simp [wOne, hi], hi]
      have hj : r j = physEigenval S hβ 1 / E.r0 := by
        simp only [r, rate, show j.val = 1 from rfl, Nat.one_ne_zero, if_false]
      have h := mul_le_mul_of_nonneg_right (hj.le.trans hFirstCap) (hw j)
      linarith only [h]
    · rw [show wOne i = 0 by simp [wOne, hi], mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (hOther i hi) (hw i)
  have hSummable : Summable (fun i => r i * w i) := by
    simpa only [pow_one] using summable_rate_moment S hβ E v 1
  have hSum := hSummable.tsum_le_tsum hPoint
    ((hwSum.mul_left c).add (hOne.mul_left (d-c)))
  rw [Summable.tsum_add (hwSum.mul_left c) (hOne.mul_left (d-c)),
    tsum_mul_left, tsum_mul_left, show (∑' i, wOne i) = w j from tsum_ite_eq j w] at hSum
  have hCorr : corr S E v 1 = ∑' i, r i * w i := by
    simpa only [Nat.zero_add, pow_one] using corr_succ_eq_spectral S hβ E v hv 0
  rw [← hCorr] at hSum
  have hMass : (∑' i, w i) ≤ 1 := by
    simpa only [w, weight, hNorm, one_pow] using (physTransferOpL2_endpoint_parseval_split S hβ v).2.1
  have hBound := mul_le_mul_of_nonneg_left hMass hc
  change η ≤ w j
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hcd)).mp
  linarith only [hEarly, hSum, hBound]

/-- A second-excitation cap and two finite moments can certify the first
excited rate directly when the late lag resolves the spectral separation. -/
theorem first_excited_ratio_le_of_window_moments
    (hv : ⟪psi0Phys S E, v⟫ = 0) (hNorm : ‖v‖ = 1)
    {b c L : ℝ} (hc : 0 ≤ c) (hcb : c < b) (hcL : c < L)
    (hSecond : physEigenval S hβ 2 / E.r0 ≤ c)
    (n : ℕ) (hLag : b < ((n+1 : ℕ) : ℝ) * (b-c))
    (hEarly : L ≤ corr S E v 1)
    (hLate : corr S E v (n+1) ≤ (L-c)/(b-c) * b^(n+1)) :
    physEigenval S hβ 1 / E.r0 ≤ b := by
  let q := physEigenval S hβ 1 / E.r0
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  change q ≤ b
  by_contra! hq
  have hb : 0 < b := hc.trans_lt hcb
  have hq0 : 0 < q := hb.trans hq
  have hqc : c < q := hcb.trans hq
  have hpos : 0 < physEigenval S hβ 1 := (div_pos_iff_of_pos_right E.r0_pos).mp hq0
  have hWeight := leading_overlap_of_first_corr_and_second_ratio S hβ E v hv hNorm hpos
    hc hqc (show q ≤ q from le_rfl) hSecond (η := (L-c)/(q-c)) (by
      have h : c + (q-c)*((L-c)/(q-c)) = L := by
        field_simp [(sub_pos.mpr hqc).ne']
        ring
      exact h.le.trans hEarly)
  have hFirst := first_rate_pow_mul_weight_le_corr S hβ E v hv hpos n
  change q^(n+1) * ⟪physEigenvec S hβ 1, v⟫^2 ≤ corr S E v (n+1) at hFirst
  have hLead := (mul_le_mul_of_nonneg_left hWeight (pow_nonneg hq0.le (n+1))).trans hFirst
  have hSlope : b/(b-c) < N := (div_lt_iff₀ (sub_pos.mpr hcb)).2 hLag
  have hRatio : 0 < q/b - 1 :=
    sub_pos.mpr ((lt_div_iff₀ hb).2 (by simpa only [one_mul] using hq))
  have hLinear : (q-c)/(b-c) < 1 + N*(q/b-1) := by
    calc
      _ = 1 + (b/(b-c))*(q/b-1) := by
        field_simp [hb.ne', (sub_pos.mpr hcb).ne']
        ring
      _ < _ := add_lt_add_right (mul_lt_mul_of_pos_right hSlope hRatio) _
  have hBern := one_add_mul_sub_le_pow
    (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (div_nonneg hq0.le hb.le)) (n+1)
  have hPow := mul_lt_mul_of_pos_left (hLinear.trans_le hBern) (pow_pos hb (n+1))
  rw [← mul_pow] at hPow
  have hCancel : b * (q/b) = q := by field_simp [hb.ne']
  rw [hCancel, ← mul_div_assoc] at hPow
  have hCross := (div_lt_iff₀ (sub_pos.mpr hcb)).1 hPow
  have hStrict : (L-c)/(b-c) * b^(n+1) < q^(n+1) * ((L-c)/(q-c)) := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc,
      div_lt_div_iff₀ (sub_pos.mpr hcb) (sub_pos.mpr hqc)]
    have hScaled := mul_lt_mul_of_pos_left hCross (sub_pos.mpr hcL)
    linarith only [hScaled]
  exact (not_le_of_gt hStrict) (hLead.trans hLate)

/-- The same two-readout criterion in the original normalization of an
arbitrary nonzero centered probe. -/
theorem first_excited_ratio_le_of_scaled_window_moments
    (hv : ⟪psi0Phys S E, v⟫ = 0) (hv₀ : v ≠ 0)
    {b c L : ℝ} (hc : 0 ≤ c) (hcb : c < b) (hcL : c < L)
    (hSecond : physEigenval S hβ 2 / E.r0 ≤ c)
    (n : ℕ) (hLag : b < ((n+1 : ℕ) : ℝ) * (b-c))
    (hEarly : L * ‖v‖^2 ≤ corr S E v 1)
    (hLate : corr S E v (n+1) ≤ ‖v‖^2 * ((L-c)/(b-c) * b^(n+1))) :
    physEigenval S hβ 1 / E.r0 ≤ b := by
  let u := ‖v‖⁻¹ • v
  have hpos := norm_pos_iff.2 hv₀
  have hNorm : ‖u‖ = 1 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hpos.ne']
  have hCenter : ⟪psi0Phys S E, u⟫ = 0 := by
    rw [show u = ‖v‖⁻¹ • v from rfl, Submodule.coe_inner, Submodule.coe_smul,
      real_inner_smul_right, ← Submodule.coe_inner, hv, mul_zero]
  have hScale : (‖v‖⁻¹)^2 * ‖v‖^2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow]
  apply first_excited_ratio_le_of_window_moments S hβ E u hCenter hNorm hc hcb hcL hSecond n hLag
  · rw [show u = ‖v‖⁻¹ • v from rfl, corr_smul]
    calc
      _ = (‖v‖⁻¹)^2 * (L * ‖v‖^2) := by rw [mul_left_comm, hScale, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hEarly (sq_nonneg _)
  · rw [show u = ‖v‖⁻¹ • v from rfl, corr_smul]
    calc
      _ ≤ (‖v‖⁻¹)^2 * (‖v‖^2 * ((L-c)/(b-c) * b^(n+1))) :=
        mul_le_mul_of_nonneg_left hLate (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, hScale, one_mul]

include hβ in
/-- The dense cofinal readout criterion yields the fixed-box transfer contraction
on the entire vacuum-orthogonal space. -/
theorem transfer_norm_le_of_dense_cofinal_corr_envelopes
    (D : Set (physSubspace S)) {a : ℕ} (ha : 1 ≤ a) {b : ℝ} (hb : 0 ≤ b)
    (hCenter : ∀ x ∈ D, ⟪psi0Phys S E, x⟫ = 0)
    (hDense : ∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 → x ∈ closure D)
    (hLate : ∀ x ∈ D, ∃ C : ℝ,
      ∃ᶠ n : ℕ in atTop, corr S E x (a + n) ≤ C * b ^ n)
    (hv : ⟪psi0Phys S E, v⟫ = 0) : ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  exact transfer_norm_le_of_first_excited_ratio S hβ E v hb
    (first_excited_ratio_le_of_dense_cofinal_corr_envelopes S hβ E D ha hb
      hCenter hDense hLate) hv

#print axioms first_excited_ratio_le_of_scaled_window_moments
#print axioms first_excited_ratio_le_of_window_moments
#print axioms leading_overlap_of_first_corr_and_second_ratio
#print axioms transfer_norm_le_of_finite_corr_and_leading_overlap
#print axioms first_excited_ratio_le_of_visible_cofinal_corr
#print axioms transfer_norm_le_of_first_excited_ratio
#print axioms transfer_norm_le_of_dense_cofinal_corr_envelopes
#print axioms corr_le_of_visible_rate_cap
#print axioms corr_le_of_dense_cofinal_corr_envelopes
#print axioms all_rates_le_of_dense_cofinal_corr_envelopes
#print axioms first_excited_ratio_le_of_dense_cofinal_corr_envelopes
#print axioms softRateBandOverlap_eq_zero_of_frequently_corr_le_geom
#print axioms rate_le_of_frequently_corr_le_geom
#print axioms rate_lt_of_frame_and_summed_soft_overlap_bounds
#print axioms finite_modes_overlap_le_softRateBandOverlap
#print axioms card_mul_visibility_le_sum_soft_overlap_bounds
#print axioms rate_lt_of_summed_soft_overlap_bounds

#print axioms softRateBandOverlap_le_polynomial_corr

#print axioms shifted_square_mul_softRateBandOverlap_le_corr

#print axioms softRateBandOverlap_nonneg
#print axioms softRateBandOverlap_mul_pow_le_corr

#print axioms softRateBandDissip_nonneg
#print axioms softRateBandDissip_mul_pow_le_corr

#print axioms centeredMark_orth
#print axioms corr_succ_eq_spectral
#print axioms susceptibility_eq_zero_add_spectral
#print axioms one_sub_harmonicRate
#print axioms susceptibility_le_of_visible_cap
#print axioms exists_visible_rate_gt_of_susceptibility
#print axioms exists_visible_rate_gt_of_marked_susceptibility
#print axioms exists_visible_rate_gt_of_finite_marked_sum

end MathIR.YM.SU2WilsonKLSusceptibility
