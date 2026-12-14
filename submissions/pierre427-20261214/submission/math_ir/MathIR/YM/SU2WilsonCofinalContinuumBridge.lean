import MathIR.YM.SU2WilsonKLSusceptibility
import MathIR.YM.SU2WilsonPeriodicKLReadout
import MathIR.YM.WilsonTransferClusteringAndCriticalPathBridge
import MathIR.YM.SU2PeriodicPlaquetteConcentration
import MathIR.YM.SU2WilsonPeriodDefectSecants
import MathIR.YM.WilsonAcceptanceRatio
import Mathlib.Algebra.QuadraticDiscriminant

/-! Dense cofinal Wilson correlator envelopes supply the scaled transfer
contraction required by the direct temporal continuum bridge. -/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace
open MeasureTheory Filter Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.YMMasterSynthesis
open MathIR.YM.ContinuumSchwingerLimitAndMassGap
open MathIR.YM.WilsonTransferClusteringAndCriticalPath

namespace MathIR.YM.SU2WilsonCofinalContinuum

open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2WilsonKLSusceptibility (corr corr_zero rate weight corr_succ_eq_spectral
  transfer_norm_le_of_dense_cofinal_corr_envelopes corr_lower_of_one_step_loss
  corr_pow_lower_of_first_ratio corr_ratio_lower_after_window)

/-- Physical Wilson transfer on the canonical gauge-invariant space, divided
by the vacuum eigenvalue. -/
noncomputable def groundNormalizedWilsonTransfer (S : SpatialSlice)
    {β : ℝ} (E : PrincipalEigenpair S β) : physSubspace S →L[ℝ] physSubspace S :=
  E.r0⁻¹ • physTransferOpL2 S β

/-- The direct continuum bridge obtains its scaled lattice contraction from
cofinal correlator envelopes on dense centered probes. Individual probes may
use different prefactors and different cofinal sets. The state norm, physical
energy and non-escape bounds are the same inputs as in the direct bridge. -/
theorem wilson_dense_cofinal_readout_to_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (ψ : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {M E_max M_phys t₀ δ₀ : ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hM : 0 ≤ M) (hE_max : 0 ≤ E_max) (hM_phys : 0 < M_phys)
    (ht₀ : 0 < t₀) (hδ₀ : 0 < δ₀)
    (hNorm : ∀ k, ‖ψ k‖ ≤ Real.sqrt M)
    (hEnergy : ∀ k, ‖ψ k - groundNormalizedWilsonTransfer (S k) (E k) (ψ k)‖ ≤ E_max * a k)
    (hLag : ∀ k, 1 ≤ lag k)
    (hCenter : ∀ k x, x ∈ D k → ⟪psi0Phys (S k) (E k), x⟫ = 0)
    (hDense : ∀ k x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k))
    (hLate : ∀ k x, x ∈ D k → ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-M_phys * a k)) ^ n)
    (hNonEscape : ∀ k,
      δ₀ ≤ ⟪vacSubtract (psi0Phys (S k) (E k)) (ψ k),
        (groundNormalizedWilsonTransfer (S k) (E k) ^ Nat.floor (t₀ / a k))
          (vacSubtract (psi0Phys (S k) (E k)) (ψ k))⟫) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let Ω := fun k => psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ) (c_inf : ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      0 ≤ c_inf ∧
      Tendsto (fun k => ⟪Ω (φ k), ψ (φ k)⟫ ^ 2) atTop (nhds c_inf) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - c_inf| ≤ M * Real.exp (-M_phys * t)) ∧
      (δ₀ ≤ S_cont t₀ - c_inf ∧
        ∃ (t₁ : ℝ) (ht₁ : 0 ≤ t₁),
          let ψ_exc := continuumTimeState S_cont hRP (t₀ / 2) (by linarith) -
            continuumTimeState S_cont hRP t₁ ht₁
          δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2 ∧ 0 < ‖ψ_exc‖) ∧
      (0 < c_inf → ∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  dsimp only
  refine wilson_physical_direct_correlator_to_continuum_gap_bridge
    (fun k => groundNormalizedWilsonTransfer (S k) (E k))
    (fun k => psi0Phys (S k) (E k)) ψ ha_pos ha_zero (fun k => psi0Phys_norm (S k) (E k))
    ?_ ?_ hM hE_max hM_phys ht₀ hδ₀ hNorm hEnergy ?_ hNonEscape
  · intro k x y
    change ⟪(E k).r0⁻¹ • physTransferOpL2 (S k) (β k) x, y⟫ =
      ⟪x, (E k).r0⁻¹ • physTransferOpL2 (S k) (β k) y⟫
    calc
      _ = (E k).r0⁻¹ * ⟪physTransferOpL2 (S k) (β k) x, y⟫ := by
        rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
      _ = (E k).r0⁻¹ * ⟪x, physTransferOpL2 (S k) (β k) y⟫ := by
        rw [physTransferOpL2_selfAdjoint]
      _ = _ := by
        symm
        rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  · intro k
    rw [groundNormalizedWilsonTransfer, smul_apply,
      physTransferOpL2_psi0Phys, smul_smul, inv_mul_cancel₀ (E k).r0_pos.ne', one_smul]
  · intro k v hv
    have hBound := transfer_norm_le_of_dense_cofinal_corr_envelopes (S k) (hβ k) (E k) v (D k)
      (hLag k) (Real.exp_pos _).le (hCenter k) (hDense k) (hLate k)
      ((mem_vacOrtho_iff (psi0Phys (S k) (E k)) v).1 hv)
    rw [groundNormalizedWilsonTransfer, smul_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (E k).r0_pos.le)]
    simpa only [div_eq_inv_mul] using hBound

/-- A positive initial centered variance and a physical energy bound give
a connected lower readout at small positive physical time. -/
theorem connected_readout_lower_of_variance_and_energy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (Ω ψ : H) (hΩ : ‖Ω‖ = 1) (hVac : T Ω = Ω)
    (hContr : ∀ x : H, ‖T x‖ ≤ ‖x‖)
    {a t M E_max d : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hE₀ : 0 ≤ E_max)
    (hNorm : ‖ψ‖ ≤ Real.sqrt M) (hEnergy : ‖ψ - T ψ‖ ≤ E_max * a)
    (hVariance : d ≤ ‖vacSubtract Ω ψ‖ ^ 2) :
    d - Real.sqrt M * E_max * t ≤
      ⟪vacSubtract Ω ψ, (T ^ Nat.floor (t / a)) (vacSubtract Ω ψ)⟫ := by
  let v := vacSubtract Ω ψ
  let n := Nat.floor (t / a)
  have hv : ‖v‖ ≤ Real.sqrt M := (vacSubtract_norm_le hΩ ψ).trans hNorm
  have hvDiff : v - T v = ψ - T ψ := by
    dsimp only [v, vacSubtract]
    rw [map_sub, map_smul, hVac]
    abel
  have hvEnergy : ‖v - T v‖ ≤ E_max * a := by rwa [hvDiff]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hMesh : (n : ℝ) * a ≤ t :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg ht ha.le))
  have hLip := transfer_correlator_lipschitz_of_energy_bound hContr v n 0
  simp only [pow_zero, one_apply_eq_self, real_inner_self_eq_norm_sq,
    Nat.cast_zero, sub_zero, abs_of_nonneg hn] at hLip
  have hCost : ‖v‖ * ‖v - T v‖ * (n : ℝ) ≤ Real.sqrt M * E_max * t := by
    calc
      _ ≤ (Real.sqrt M * (E_max * a)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hv hvEnergy (norm_nonneg _) (Real.sqrt_nonneg _)) hn
      _ = (Real.sqrt M * E_max) * ((n : ℝ) * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMesh (mul_nonneg (Real.sqrt_nonneg _) hE₀)
  exact (sub_le_sub hVariance hCost).trans (by
    linarith only [(abs_le.mp hLip).1])

/-- For the canonical Wilson transfer, the fixed-volume contraction used by
the variance criterion follows from its Perron eigenvalue. -/
theorem groundNormalizedWilsonTransfer_norm_le (S : SpatialSlice) {β : ℝ}
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (x : physSubspace S) :
    ‖groundNormalizedWilsonTransfer S E x‖ ≤ ‖x‖ := by
  rw [groundNormalizedWilsonTransfer, smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr E.r0_pos.le)]
  calc
    _ ≤ E.r0⁻¹ * (‖physTransferOpL2 S β‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((physTransferOpL2 S β).le_opNorm x) (inv_nonneg.mpr E.r0_pos.le)
    _ = ‖x‖ := by
      rw [← (physTransferOpL2_spectral S hβ).2.1,
        (physEigenval_zero_eq_r0 S hβ E).1, ← mul_assoc, inv_mul_cancel₀ E.r0_pos.ne', one_mul]

/-- A uniform positive variance floor supplies one common physical time and
a common lower bound for the non-escape premise. -/
theorem wilson_nonescape_of_uniform_variance_floor
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (ψ : ∀ k, physSubspace (S k))
    {M E_max d : ℝ} (hd : 0 < d) (hE₀ : 0 ≤ E_max) (ha : ∀ k, 0 < a k)
    (hNorm : ∀ k, ‖ψ k‖ ≤ Real.sqrt M)
    (hEnergy : ∀ k, ‖ψ k - groundNormalizedWilsonTransfer (S k) (E k) (ψ k)‖ ≤ E_max * a k)
    (hVariance : ∀ k, d ≤ ‖vacSubtract (psi0Phys (S k) (E k)) (ψ k)‖ ^ 2) :
    let t := d / (2 * (Real.sqrt M * E_max + 1))
    0 < t ∧ ∀ k, d / 2 ≤ ⟪vacSubtract (psi0Phys (S k) (E k)) (ψ k),
      (groundNormalizedWilsonTransfer (S k) (E k) ^ Nat.floor (t / a k))
        (vacSubtract (psi0Phys (S k) (E k)) (ψ k))⟫ := by
  dsimp only
  let L := Real.sqrt M * E_max
  let t := d / (2 * (L + 1))
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hE₀
  have hDen : 0 < 2 * (L + 1) := by positivity
  have ht : 0 < t := div_pos hd hDen
  have htEq : (2 * (L + 1)) * t = d := by
    change (2 * (L + 1)) * (d / (2 * (L + 1))) = d
    field_simp
  have hCost : L * t ≤ d / 2 := by nlinarith only [htEq, ht.le]
  refine ⟨ht, fun k => ?_⟩
  have hFix : groundNormalizedWilsonTransfer (S k) (E k) (psi0Phys (S k) (E k)) =
      psi0Phys (S k) (E k) := by
    rw [groundNormalizedWilsonTransfer, smul_apply, physTransferOpL2_psi0Phys, smul_smul,
      inv_mul_cancel₀ (E k).r0_pos.ne', one_smul]
  have hLower := connected_readout_lower_of_variance_and_energy
    (groundNormalizedWilsonTransfer (S k) (E k)) (psi0Phys (S k) (E k)) (ψ k)
    (psi0Phys_norm (S k) (E k)) hFix (groundNormalizedWilsonTransfer_norm_le (S k) (hβ k) (E k))
    (ha k) ht.le hE₀ (hNorm k) (hEnergy k) (hVariance k)
  change d - L * t ≤ _ at hLower
  exact (show d / 2 ≤ d - L * t by linarith only [hCost]).trans hLower

#print axioms connected_readout_lower_of_variance_and_energy
#print axioms wilson_nonescape_of_uniform_variance_floor
/-- The dense cofinal readout and a uniform centered variance floor supply
the scaled contraction and short-time non-escape inputs of the continuum bridge. -/
theorem wilson_dense_cofinal_readout_and_variance_to_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (ψ : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {M E_max M_phys d : ℝ}
    (ha_pos : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hM : 0 ≤ M) (hE_max : 0 ≤ E_max) (hM_phys : 0 < M_phys)
    (hd : 0 < d)
    (hNorm : ∀ k, ‖ψ k‖ ≤ Real.sqrt M)
    (hEnergy : ∀ k, ‖ψ k - groundNormalizedWilsonTransfer (S k) (E k) (ψ k)‖ ≤ E_max * a k)
    (hLag : ∀ k, 1 ≤ lag k)
    (hCenter : ∀ k x, x ∈ D k → ⟪psi0Phys (S k) (E k), x⟫ = 0)
    (hDense : ∀ k x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k))
    (hLate : ∀ k x, x ∈ D k → ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-M_phys * a k)) ^ n)
    (hVariance : ∀ k, d ≤ ‖vacSubtract (psi0Phys (S k) (E k)) (ψ k)‖ ^ 2) :
    let t₀ := d / (2 * (Real.sqrt M * E_max + 1))
    let δ₀ := d / 2
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let Ω := fun k => psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ) (c_inf : ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      0 ≤ c_inf ∧
      Tendsto (fun k => ⟪Ω (φ k), ψ (φ k)⟫ ^ 2) atTop (nhds c_inf) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - c_inf| ≤ M * Real.exp (-M_phys * t)) ∧
      (δ₀ ≤ S_cont t₀ - c_inf ∧
        ∃ (t₁ : ℝ) (ht₁ : 0 ≤ t₁),
          let ψ_exc := continuumTimeState S_cont hRP (t₀ / 2) (by dsimp [t₀]; positivity) -
            continuumTimeState S_cont hRP t₁ ht₁
          δ₀ / 2 ≤ ‖ψ_exc‖ ^ 2 ∧ 0 < ‖ψ_exc‖) ∧
      (0 < c_inf → ∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  obtain ⟨ht, hNE⟩ := wilson_nonescape_of_uniform_variance_floor S hβ E ψ hd hE_max ha_pos
    hNorm hEnergy hVariance
  exact wilson_dense_cofinal_readout_to_continuum_decay S hβ E ψ D lag
    ha_pos ha_zero hM hE_max hM_phys ht (half_pos hd) hNorm hEnergy
    hLag hCenter hDense hLate hNE

#print axioms wilson_dense_cofinal_readout_and_variance_to_continuum_decay
private theorem transfer_smoothing_scalar {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (n : ℕ) :
    (1 - r) * r ^ n ≤ 1 / ((n : ℝ) + 1) := by
  have hsum : (∑ _i ∈ Finset.range (n + 1), r ^ n) ≤ ∑ i ∈ Finset.range (n + 1), r ^ i :=
    Finset.sum_le_sum fun i hi =>
      pow_le_pow_of_le_one hr₀ hr₁ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hmul := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hr₁)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, geom_sum_mul_neg, Nat.cast_succ] at hmul
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
  calc
    _ = ((n : ℝ) + 1) * r ^ n * (1 - r) := by ring
    _ ≤ 1 - r ^ (n + 1) := hmul
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr₀ _)

private theorem groundNormalizedWilsonTransfer_symm (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (x y : physSubspace S) :
    ⟪groundNormalizedWilsonTransfer S E x, y⟫ = ⟪x, groundNormalizedWilsonTransfer S E y⟫ := by
  change ⟪E.r0⁻¹ • physTransferOpL2 S β x, y⟫ =
    ⟪x, E.r0⁻¹ • physTransferOpL2 S β y⟫
  rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner,
    physTransferOpL2_selfAdjoint]
  symm
  rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]

private theorem groundNormalizedWilsonCorr_eq (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (v : physSubspace S) (k : ℕ) :
    ⟪v, (groundNormalizedWilsonTransfer S E ^ k) v⟫ = corr S E v k := by
  let T := groundNormalizedWilsonTransfer S E
  have hPow (k : ℕ) : (T ^ k) v = E.r0⁻¹ ^ k • ((physTransferOpL2 S β) ^ k) v := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ' T k, pow_succ' (physTransferOpL2 S β) k, mul_apply_eq_comp,
          mul_apply_eq_comp, ih]
        change E.r0⁻¹ • (physTransferOpL2 S β) (E.r0⁻¹ ^ k • ((physTransferOpL2 S β) ^ k) v) = _
        rw [map_smul, smul_smul, pow_succ']
  rw [hPow, corr, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
    ← Submodule.coe_inner]

/-- Retained squared overlap after n preparation steps is the canonical
correlator at twice the preparation lag. -/
theorem groundNormalizedWilson_pow_norm_sq_eq_corr (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (v : physSubspace S) (n : ℕ) :
    ‖(groundNormalizedWilsonTransfer S E ^ n) v‖ ^ 2 = corr S E v (n + n) := by
  rw [← real_inner_self_eq_norm_sq, selfAdjoint_pow_symm (groundNormalizedWilsonTransfer_symm S E) n,
    ← mul_apply_eq_comp, ← pow_add, groundNormalizedWilsonCorr_eq]

/-- A packet propagated by `p` steps reads the same correlator shifted by
`p` at each endpoint. This permits the first-ratio input to use strictly
positive lags of the original packet. -/
theorem groundNormalizedWilson_corr_pow_shift (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (v : physSubspace S) (p m : ℕ) :
    corr S E ((groundNormalizedWilsonTransfer S E ^ p) v) m =
      corr S E v (p + m + p) := by
  rw [← groundNormalizedWilsonCorr_eq, selfAdjoint_pow_symm
    (groundNormalizedWilsonTransfer_symm S E) p, ← mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← pow_add, ← pow_add, groundNormalizedWilsonCorr_eq]

/-- Propagating a centered Wilson vector by `n` positive transfer steps
reduces its one-step physical energy numerator by a factor `1/(n+1)`. -/
theorem wilson_temporal_smoothing_transfer_difference_le
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) (n : ℕ) (hn : 1 ≤ n) :
    let T := groundNormalizedWilsonTransfer S E
    ‖(T ^ n) v - T ((T ^ n) v)‖ ≤ ‖v‖ / ((n : ℝ) + 1) := by
  dsimp only
  let T := groundNormalizedWilsonTransfer S E
  have hPair (i j : ℕ) : ⟪(T ^ i) v, (T ^ j) v⟫ = corr S E v (i + j) := by
    rw [selfAdjoint_pow_symm (groundNormalizedWilsonTransfer_symm S E) i,
      ← mul_apply_eq_comp, ← pow_add, groundNormalizedWilsonCorr_eq]
  let r := rate S hβ E
  let w := weight S hβ v
  let moment := fun (k : ℕ) j => r j ^ k * w j
  have hr (j : physPosIdx S hβ) : 0 ≤ r j ∧ r j ≤ 1 := by
    dsimp [r, rate]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨div_nonneg j.property.le E.r0_pos.le, (div_le_one E.r0_pos).2
        (((physTransferOpL2_spectral S hβ).2.2.1 (Nat.zero_le j.val)).trans_eq
          (physEigenval_zero_eq_r0 S hβ E).1)⟩
  have hw (j : physPosIdx S hβ) : 0 ≤ w j := sq_nonneg _
  have hwSum : Summable w := (physTransferOpL2_endpoint_parseval_split S hβ v).1
  have hmSum (k : ℕ) : Summable (moment k) := hwSum.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (hr j).1 k) (hw j))
    (fun j => by simpa only [moment, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) (hr j).1 (hr j).2) (hw j))
  have hm (k : ℕ) (hk : 1 ≤ k) : (∑' j, moment k j) = corr S E v k := by
    have h := corr_succ_eq_spectral S hβ E v hv (k - 1)
    rw [show k - 1 + 1 = k by omega] at h
    exact h.symm
  let sqTerm := fun j => ((1 - r j) * r j ^ n) ^ 2 * w j
  have hSqEq (j) : sqTerm j = moment (n + n + 1 + 1) j -
      2 * moment (n + n + 1) j + moment (n + n) j := by
    dsimp [sqTerm, moment]
    simp only [pow_add, pow_one]
    ring
  have hTerm (j) : sqTerm j ≤ (1 / ((n : ℝ) + 1)) ^ 2 * w j :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hr j).2)
      (pow_nonneg (hr j).1 n)) (transfer_smoothing_scalar (hr j).1 (hr j).2 n) 2) (hw j)
  have hUpper := hwSum.mul_left ((1 / ((n : ℝ) + 1)) ^ 2)
  have hSqSum := hUpper.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (hw j)) hTerm
  have hSq := hSqSum.tsum_le_tsum hTerm hUpper
  have hSub := (hmSum (n+n+1+1)).sub ((hmSum (n+n+1)).mul_left 2)
  rw [tsum_congr hSqEq, hSub.tsum_add (hmSum (n+n)),
    (hmSum (n+n+1+1)).tsum_sub ((hmSum (n+n+1)).mul_left 2),
    tsum_mul_left, tsum_mul_left, hm _ (by omega), hm _ (by omega), hm _ (by omega)] at hSq
  have hEnergy : ‖(T ^ n) v - T ((T ^ n) v)‖ ^ 2 =
      corr S E v (n+n+1+1) - 2 * corr S E v (n+n+1) + corr S E v (n+n) := by
    rw [← mul_apply_eq_comp, ← pow_succ']
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hPair, hPair, hPair]
    rw [show n + (n + 1) = n+n+1 by omega, show n+1+(n+1) = n+n+1+1 by omega]
    ring
  rw [← hEnergy] at hSq
  have hBound := hSq.trans (mul_le_mul_of_nonneg_left
    (physTransferOpL2_endpoint_parseval_split S hβ v).2.1 (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  convert hBound using 1
  ring

/-- Fixed positive physical-time smoothing supplies the uniform energy
bound used by the continuum bridge, from a uniform norm bound on the
unsmoothed states. The variance of the smoothed state is a separate input. -/
theorem wilson_energy_bound_of_physical_time_smoothing
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0)
    {a σ K : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hK : ‖v‖ ≤ K) :
    let T := groundNormalizedWilsonTransfer S E
    let ψ := (T ^ (Nat.floor (σ / a) + 1)) v
    ‖ψ‖ ≤ K ∧ ‖ψ - T ψ‖ ≤ (K / σ) * a := by
  dsimp only
  let T := groundNormalizedWilsonTransfer S E
  let n := Nat.floor (σ / a) + 1
  refine ⟨(contraction_pow_norm_le (groundNormalizedWilsonTransfer_norm_le S hβ E) n v).trans hK, ?_⟩
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hStep := wilson_temporal_smoothing_transfer_difference_le S hβ E v hv n hn
  have hFloor : σ / a < (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (σ / a)
  have hMesh : σ ≤ ((n : ℝ) + 1) * a :=
    (div_le_iff₀ ha).1 (hFloor.le.trans (le_add_of_nonneg_right zero_le_one))
  have hRecip : 1 / ((n : ℝ) + 1) ≤ a / σ := by
    apply (div_le_div_iff₀ (by positivity) hσ).2
    simpa only [one_mul, mul_comm a] using hMesh
  calc
    _ ≤ ‖v‖ / ((n : ℝ) + 1) := hStep
    _ ≤ K / ((n : ℝ) + 1) := div_le_div_of_nonneg_right hK (by positivity)
    _ = K * (1 / ((n : ℝ) + 1)) := by ring
    _ ≤ K * (a / σ) := mul_le_mul_of_nonneg_left hRecip ((norm_nonneg v).trans hK)
    _ = (K / σ) * a := by ring

/-- Normalize the Wilson packet after a fixed positive physical preparation time. -/
noncomputable def normalizedWilsonPreparedState (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (v : physSubspace S) (a σ : ℝ) : physSubspace S :=
  let w := (groundNormalizedWilsonTransfer S E ^ (Nat.floor (σ / a) + 1)) v
  ‖w‖⁻¹ • w

/-- A dimensionless lower bound on retained squared overlap controls the
energy of the unit prepared packet. No absolute lower norm of the input
vector is needed. -/
theorem normalizedWilsonPreparedState_bounds
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) (hv₀ : v ≠ 0)
    {a σ ρ : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hKeep : ρ * ‖v‖ ^ 2 ≤
      ‖(groundNormalizedWilsonTransfer S E ^ (Nat.floor (σ / a) + 1)) v‖ ^ 2) :
    let ψ := normalizedWilsonPreparedState S E v a σ
    ‖ψ‖ = 1 ∧ ⟪psi0Phys S E, ψ⟫ = 0 ∧
      ‖ψ - groundNormalizedWilsonTransfer S E ψ‖ ≤ (1 / (σ * Real.sqrt ρ)) * a := by
  dsimp only
  let T := groundNormalizedWilsonTransfer S E
  let w := (T ^ (Nat.floor (σ / a) + 1)) v
  have hsqrt : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ
  have hvPos := norm_pos_iff.2 hv₀
  have hLower : Real.sqrt ρ * ‖v‖ ≤ ‖w‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg w)
    rw [mul_pow, Real.sq_sqrt hρ.le]
    exact hKeep
  have hw : 0 < ‖w‖ := (mul_pos hsqrt hvPos).trans_le hLower
  have hEnergy := (wilson_energy_bound_of_physical_time_smoothing S hβ E v hv
    ha hσ (le_refl ‖v‖)).2
  have hVac : T (psi0Phys S E) = psi0Phys S E := by
    rw [show T = E.r0⁻¹ • physTransferOpL2 S β by rfl, smul_apply,
      physTransferOpL2_psi0Phys, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]
  have hVacPow (n : ℕ) : (T ^ n) (psi0Phys S E) = psi0Phys S E := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hVac]
  have hwCenter : ⟪psi0Phys S E, w⟫ = 0 := by
    dsimp only [w]
    rw [← selfAdjoint_pow_symm (groundNormalizedWilsonTransfer_symm S E), hVacPow, hv]
  change ‖‖w‖⁻¹ • w‖ = 1 ∧ ⟪psi0Phys S E, ‖w‖⁻¹ • w⟫ = 0 ∧
    ‖‖w‖⁻¹ • w - T (‖w‖⁻¹ • w)‖ ≤ (1 / (σ * Real.sqrt ρ)) * a
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hw).le, inv_mul_cancel₀ hw.ne']
  · rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right,
      ← Submodule.coe_inner, hwCenter, mul_zero]
  · rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_pos.mpr hw).le]
    calc
      _ ≤ ‖w‖⁻¹ * ((‖v‖ / σ) * a) :=
        mul_le_mul_of_nonneg_left hEnergy (inv_pos.mpr hw).le
      _ = (‖v‖ / ‖w‖) * (a / σ) := by ring
      _ ≤ (1 / Real.sqrt ρ) * (a / σ) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg ha.le hσ.le)
        exact (div_le_div_iff₀ hw hsqrt).2 (by simpa only [one_mul, mul_comm ‖v‖] using hLower)
      _ = _ := by ring

/-- The prepared temporal continuum theorem only needs a certified
fixed-cutoff contraction on centered vectors. -/
theorem wilson_prepared_to_continuum_decay_of_contraction
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    {σ ρ mass : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0) (hv₀ : ∀ k, v k ≠ 0)
    (hKeep : ∀ k, ρ * ‖v k‖ ^ 2 ≤
      ‖(groundNormalizedWilsonTransfer (S k) (E k) ^ (Nat.floor (σ / a k) + 1)) (v k)‖ ^ 2)
    (hContract : ∀ k (x : physSubspace (S k)), ⟪psi0Phys (S k) (E k), x⟫ = 0 →
      ‖physTransferOpL2 (S k) (β k) x‖ / (E k).r0 ≤ Real.exp (-mass * a k) * ‖x‖) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  dsimp only
  let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
  let Ω := fun k => psi0Phys (S k) (E k)
  let u := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ
  let ψ := fun k => u k + Ω k
  have hPrepared (k) := normalizedWilsonPreparedState_bounds (S k) (hβ k) (E k) (v k)
    (hv k) (hv₀ k) (ha k) hσ hρ (hKeep k)
  have hVac (k) : T k (Ω k) = Ω k := by
    dsimp [T, Ω, groundNormalizedWilsonTransfer]
    rw [smul_apply, physTransferOpL2_psi0Phys, smul_smul, inv_mul_cancel₀ (E k).r0_pos.ne', one_smul]
  have hNorm (k) : ‖ψ k‖ ≤ Real.sqrt 4 := by
    have hb := norm_add_le (u k) (Ω k)
    have hu : ‖u k‖ = 1 := (hPrepared k).1
    rw [hu, show ‖Ω k‖ = 1 from psi0Phys_norm (S k) (E k)] at hb
    have hsqrt : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    rw [hsqrt]
    change ‖u k + Ω k‖ ≤ (2 : ℝ)
    linarith only [hb]
  have hVacOverlap (k) : ⟪Ω k, ψ k⟫ = 1 := by
    have hu : ⟪Ω k, u k⟫ = 0 := (hPrepared k).2.1
    rw [show ψ k = u k + Ω k by rfl, inner_add_right, hu, zero_add,
      real_inner_self_eq_norm_sq, show ‖Ω k‖ = 1 from psi0Phys_norm (S k) (E k), one_pow]
  have hVariance (k) : 1 ≤ ‖vacSubtract (Ω k) (ψ k)‖ ^ 2 := by
    have hC : vacSubtract (Ω k) (ψ k) = u k := by
      rw [vacSubtract, hVacOverlap k, one_smul]
      dsimp [ψ]
      abel
    rw [hC, show ‖u k‖ = 1 from (hPrepared k).1, one_pow]
  have hE (k) : ‖ψ k - T k (ψ k)‖ ≤ (1 / (σ * Real.sqrt ρ)) * a k := by
    have hEq : ψ k - T k (ψ k) = u k - T k (u k) := by
      rw [show ψ k = u k + Ω k by rfl, map_add, hVac k]
      abel
    rw [hEq]
    exact (hPrepared k).2.2
  have hEnergyNonneg : 0 ≤ 1 / (σ * Real.sqrt ρ) := by positivity
  obtain ⟨ht, hNE⟩ := wilson_nonescape_of_uniform_variance_floor S hβ E ψ
    (show (0:ℝ) < 1 by norm_num) hEnergyNonneg ha hNorm hE hVariance
  have hGap (k : ℕ) (x : physSubspace (S k)) (hx : x ∈ vacOrtho (Ω k)) :
      ‖T k x‖ ≤ Real.exp (-mass * a k) * ‖x‖ := by
    have h := hContract k x ((mem_vacOrtho_iff (Ω k) x).1 hx)
    rw [show T k = (E k).r0⁻¹ • physTransferOpL2 (S k) (β k) by rfl,
      smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (E k).r0_pos.le)]
    simpa only [div_eq_inv_mul] using h
  obtain ⟨φ, S_cont, c_inf, hRP, hMono, _, hCLimit, hSeq, hDecay, hExc, hDim⟩ :=
    wilson_physical_direct_correlator_to_continuum_gap_bridge T Ω ψ ha ha_zero
      (fun k => psi0Phys_norm (S k) (E k))
      (fun k => groundNormalizedWilsonTransfer_symm (S k) (E k)) hVac
      (by norm_num : 0 ≤ (4 : ℝ)) hEnergyNonneg hMass ht
      (by norm_num : 0 < (1 : ℝ) / 2) hNorm hE hGap hNE
  have hCLimit' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds c_inf) := by
    simpa only [hVacOverlap, one_pow] using hCLimit
  have hCOne : c_inf = 1 := tendsto_nhds_unique hCLimit' tendsto_const_nhds
  refine ⟨φ, S_cont, hRP, hMono, hSeq, ?_, ?_, hDim (by rw [hCOne]; norm_num)⟩
  · simpa only [hCOne] using hDecay
  · obtain ⟨t, ht, hLower, _⟩ := hExc.2
    exact ⟨_, by convert hLower using 1; norm_num⟩

/-- With a uniform retained fraction, preparation and normalization supply
the state norm, energy bound and variance floor for the dense cofinal
continuum bridge. A unit vacuum component fixes the limiting subtraction. -/
theorem wilson_prepared_readout_to_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {σ ρ mass : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0) (hv₀ : ∀ k, v k ≠ 0)
    (hKeep : ∀ k, ρ * ‖v k‖ ^ 2 ≤
      ‖(groundNormalizedWilsonTransfer (S k) (E k) ^ (Nat.floor (σ / a k) + 1)) (v k)‖ ^ 2)
    (hLag : ∀ k, 1 ≤ lag k)
    (hCenter : ∀ k x, x ∈ D k → ⟪psi0Phys (S k) (E k), x⟫ = 0)
    (hDense : ∀ k x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k))
    (hLate : ∀ k x, x ∈ D k → ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  exact wilson_prepared_to_continuum_decay_of_contraction S hβ E v hσ hρ hMass
    ha ha_zero hv hv₀ hKeep (fun k x hx =>
      transfer_norm_le_of_dense_cofinal_corr_envelopes (S k) (hβ k) (E k) x (D k)
        (hLag k) (Real.exp_pos _).le (hCenter k) (hDense k) (hLate k) hx)

/-- The retained-correlator ratio and dense late-time readout bounds may be
certified on one cofinal set of cutoffs. The resulting temporal continuum
subsequence stays within that same set. -/
theorem wilson_prepared_readout_to_continuum_decay_of_frequently_joint
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {σ ρ mass : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0) (hv₀ : ∀ k, v k ≠ 0)
    (hLag : ∀ k, 1 ≤ lag k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (let n := Nat.floor (σ / a k) + 1
       ρ * corr (S k) (E k) (v k) 0 ≤ corr (S k) (E k) (v k) (n + n)) ∧
      (∀ x ∈ D k, ⟪psi0Phys (S k) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            ρ * corr (S j) (E j) (v j) 0 ≤ corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  obtain ⟨idx, hidx, hUse⟩ := extraction_of_frequently_atTop hJoint
  have hKeep (k : ℕ) : ρ * ‖v (idx k)‖ ^ 2 ≤
      ‖(groundNormalizedWilsonTransfer (S (idx k)) (E (idx k)) ^
        (Nat.floor (σ / a (idx k)) + 1)) (v (idx k))‖ ^ 2 := by
    rw [groundNormalizedWilson_pow_norm_sq_eq_corr, ← corr_zero]
    exact (hUse k).1
  obtain ⟨φ, S_cont, hRP, hφ, hConv, hDecay, hExc, hDim⟩ :=
    wilson_prepared_readout_to_continuum_decay (fun k => S (idx k))
      (fun k => hβ (idx k)) (fun k => E (idx k)) (fun k => v (idx k))
      (fun k => D (idx k)) (fun k => lag (idx k)) hσ hρ hMass
      (fun k => ha (idx k)) (ha_zero.comp hidx.tendsto_atTop)
      (fun k => hv (idx k)) (fun k => hv₀ (idx k)) hKeep
      (fun k => hLag (idx k)) (fun k => (hUse k).2.1)
      (fun k => (hUse k).2.2.1) (fun k => (hUse k).2.2.2)
  exact ⟨idx ∘ φ, S_cont, hRP, hidx.comp hφ, fun k => (hUse (φ k)).1,
    hConv, hDecay, hExc, hDim⟩

/-- A nonzero centered packet certified by the same dense cofinal envelope
cannot retain a fraction exceeding the envelope at twice its preparation
lag. The strict inequality uses the first lattice time beyond preparation. -/
theorem wilson_retained_correlator_fraction_lt_of_dense_cofinal
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) (hv₀ : v ≠ 0)
    (D : Set (physSubspace S)) {lag : ℕ} (hLag : 1 ≤ lag)
    {a σ mass ρ : ℝ} (ha : 0 < a) (hMass : 0 < mass)
    (hCenter : ∀ x ∈ D, ⟪psi0Phys S E, x⟫ = 0)
    (hDense : ∀ x, ⟪psi0Phys S E, x⟫ = 0 → x ∈ closure D)
    (hLate : ∀ x ∈ D, ∃ C : ℝ, ∃ᶠ j : ℕ in atTop,
      corr S E x (lag + j) ≤ C * (Real.exp (-mass * a)) ^ j)
    (hKeep : ρ * corr S E v 0 ≤ corr S E v
      ((Nat.floor (σ / a) + 1) + (Nat.floor (σ / a) + 1))) :
    let n := Nat.floor (σ / a) + 1
    ρ ≤ (Real.exp (-mass * a)) ^ (n + n) ∧ ρ < Real.exp (-2 * mass * σ) := by
  dsimp only
  let n := Nat.floor (σ / a) + 1
  have hRead := MathIR.YM.SU2WilsonKLSusceptibility.corr_le_of_dense_cofinal_corr_envelopes
    S hβ E v D hLag
    (Real.exp_pos (-mass * a)).le hCenter hDense hLate hv (n + n)
  rw [corr_zero] at hKeep
  have hCap : ρ ≤ (Real.exp (-mass * a)) ^ (n + n) :=
    le_of_mul_le_mul_right (hKeep.trans hRead) (sq_pos_of_pos (norm_pos_iff.mpr hv₀))
  have hTime : σ < (n : ℝ) * a :=
    (div_lt_iff₀ ha).mp (by
      simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (σ / a))
  refine ⟨hCap, hCap.trans_lt ?_⟩
  rw [← Real.exp_nat_mul]
  apply Real.exp_lt_exp.mpr
  push_cast
  nlinarith only [mul_lt_mul_of_pos_left hTime hMass]

#print axioms wilson_retained_correlator_fraction_lt_of_dense_cofinal

/-- The same-cutoff dense late envelope forces a minimum relative loss
at the first canonical Wilson transfer step. -/
theorem wilson_one_step_loss_ge_of_dense_cofinal
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) (hv₀ : v ≠ 0)
    (D : Set (physSubspace S)) {lag : ℕ} (hLag : 1 ≤ lag)
    {a mass K : ℝ} (ha : 0 < a) (hMass : 0 ≤ mass)
    (hCenter : ∀ x ∈ D, ⟪psi0Phys S E, x⟫ = 0)
    (hDense : ∀ x, ⟪psi0Phys S E, x⟫ = 0 → x ∈ closure D)
    (hLate : ∀ x ∈ D, ∃ C : ℝ, ∃ᶠ j : ℕ in atTop,
      corr S E x (lag + j) ≤ C * (Real.exp (-mass * a)) ^ j)
    (hLoss : corr S E v 0 - corr S E v 1 ≤ K * a * corr S E v 0) :
    1 - Real.exp (-mass * a) ≤ K * a ∧ mass / (1 + mass * a) ≤ K := by
  have hRead := MathIR.YM.SU2WilsonKLSusceptibility.corr_le_of_dense_cofinal_corr_envelopes
    S hβ E v D hLag (Real.exp_pos (-mass * a)).le hCenter hDense hLate hv 1
  rw [pow_one] at hRead
  rw [corr_zero] at hLoss
  have hNorm : 0 < ‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hExp : 1 - Real.exp (-mass * a) ≤ K * a :=
    le_of_mul_le_mul_right (by nlinarith only [hRead, hLoss]) hNorm
  have hDen : 0 < 1 + mass * a := by positivity
  have hInv : Real.exp (-mass * a) ≤ 1 / (1 + mass * a) := by
    have ht : 1 + mass * a ≤ Real.exp (mass * a) := by
      rw [add_comm 1]
      exact Real.add_one_le_exp (mass * a)
    simpa only [neg_mul, Real.exp_neg, one_div] using one_div_le_one_div_of_le hDen ht
  have hRat : mass * a / (1 + mass * a) ≤ 1 - Real.exp (-mass * a) := by
    calc
      _ = 1 - 1 / (1 + mass * a) := by field_simp; ring
      _ ≤ _ := sub_le_sub_left hInv _
  refine ⟨hExp, le_of_mul_le_mul_right ?_ ha⟩
  calc
    mass / (1 + mass * a) * a = mass * a / (1 + mass * a) := by ring
    _ ≤ K * a := hRat.trans hExp

/-- Any common first-step loss coefficient for nonzero centered packets
along a vanishing-mesh Wilson family must dominate the physical decay mass. -/
theorem wilson_mass_le_one_step_loss_coefficient_of_dense_cofinal
    (S : ℕ → SpatialSlice) (β : ℕ → ℝ) (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (ha₀ : Tendsto a atTop (𝓝 0))
    {mass K : ℝ} (hMass : 0 ≤ mass) (hLag : ∀ k, 1 ≤ lag k)
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0) (hv₀ : ∀ k, v k ≠ 0)
    (hCenter : ∀ k x, x ∈ D k → ⟪psi0Phys (S k) (E k), x⟫ = 0)
    (hDense : ∀ k x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k))
    (hLate : ∀ k x, x ∈ D k → ∃ C : ℝ, ∃ᶠ j : ℕ in atTop,
      corr (S k) (E k) x (lag k + j) ≤ C * (Real.exp (-mass * a k)) ^ j)
    (hLoss : ∀ k, corr (S k) (E k) (v k) 0 - corr (S k) (E k) (v k) 1 ≤
      K * a k * corr (S k) (E k) (v k) 0) :
    mass ≤ K := by
  have hDen : Tendsto (fun k => 1 + mass * a k) atTop (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero, add_zero] using (ha₀.const_mul mass).const_add 1
  have hLim : Tendsto (fun k => K * (1 + mass * a k)) atTop (𝓝 K) := by
    simpa only [mul_one] using hDen.const_mul K
  refine ge_of_tendsto' hLim fun k => ?_
  have hPos : 0 < 1 + mass * a k :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hMass (ha k).le))
  apply (div_le_iff₀ hPos).mp
  exact (wilson_one_step_loss_ge_of_dense_cofinal (S k) (hβ k) (E k) (v k) (hv k) (hv₀ k)
    (D k) (hLag k) (ha k) hMass (hCenter k) (hDense k) (hLate k) (hLoss k)).2

#print axioms wilson_one_step_loss_ge_of_dense_cofinal
#print axioms wilson_mass_le_one_step_loss_coefficient_of_dense_cofinal

private theorem wilson_preparation_lag_mul_le {a σ : ℝ}
    (ha : 0 < a) (hσ : 0 ≤ σ) :
    ((Nat.floor (σ / a) + 1 : ℕ) : ℝ) * a ≤ σ + a := by
  have h := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hσ ha.le))
  push_cast
  nlinarith only [h]

/-- A measured one-step loss per unit physical time supplies the retained
fraction required by the prepared-state continuum bridge, with the
transfer-step rounding charged to the available margin. -/
theorem wilson_retained_ratio_of_one_step_loss
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0)
    {a σ K ρ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hMargin : 2 * K * (σ + a) ≤ 1 - ρ)
    (hLoss : corr S E v 0 - corr S E v 1 ≤ K * a * corr S E v 0) :
    let n := Nat.floor (σ / a) + 1
    ρ * corr S E v 0 ≤ corr S E v (n + n) := by
  dsimp only
  let n := Nat.floor (σ / a) + 1
  have hn : 0 < n := Nat.succ_pos _
  have hLag : n + n - 1 + 1 = n + n := by omega
  have hCorr := corr_lower_of_one_step_loss S hβ E v hv (n + n - 1)
  rw [hLag] at hCorr
  have hMesh : (n : ℝ) * a ≤ σ + a := wilson_preparation_lag_mul_le ha hσ
  have hCost : ((n + n : ℕ) : ℝ) * (K * a) ≤ 1 - ρ := by
    calc
      _ = (2 * K) * ((n : ℝ) * a) := by push_cast; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hMesh (by positivity)).trans hMargin
  have hNonneg : 0 ≤ corr S E v 0 := by rw [corr_zero]; positivity
  have hBound :=
    (mul_le_mul_of_nonneg_left hLoss (Nat.cast_nonneg (n + n))).trans
      (show ((n + n : ℕ) : ℝ) * (K * a * corr S E v 0) ≤
        (1 - ρ) * corr S E v 0 by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hCost hNonneg)
  change ρ * corr S E v 0 ≤ corr S E v (n + n)
  linarith only [hCorr, hBound]

/-- The power lower bound from the first transfer ratio yields a positive
retained fraction at any finite preparation lag. -/
theorem wilson_retained_ratio_of_first_ratio
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0)
    (a σ : ℝ) {q ρ : ℝ} (hq : 0 < q)
    (hFirst : q * corr S E v 0 ≤ corr S E v 1)
    (hMargin : let n := Nat.floor (σ / a) + 1; ρ ≤ q^(n+n)) :
    let n := Nat.floor (σ / a) + 1
    ρ * corr S E v 0 ≤ corr S E v (n+n) := by
  dsimp only at hMargin ⊢
  let n := Nat.floor (σ / a) + 1
  have hn : 0 < n := Nat.succ_pos _
  have hLag : n + n - 1 + 1 = n + n := by omega
  have hCorr := corr_pow_lower_of_first_ratio S hβ E v hv (n+n-1) hq hFirst
  rw [hLag] at hCorr
  exact (mul_le_mul_of_nonneg_right hMargin (by rw [corr_zero]; positivity)).trans hCorr

/-- A one-step upper effective-mass bound in physical units supplies an
exponential survival fraction at any fixed physical preparation time. -/
theorem wilson_retained_ratio_of_effective_mass_bound
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0)
    {a σ K : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hFirst : Real.exp (-K * a) * corr S E v 0 ≤ corr S E v 1) :
    let n := Nat.floor (σ / a) + 1
    Real.exp (-2 * K * (σ + a)) * corr S E v 0 ≤ corr S E v (n+n) := by
  apply wilson_retained_ratio_of_first_ratio S hβ E v hv a σ (Real.exp_pos _) hFirst
  dsimp only
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (wilson_preparation_lag_mul_le ha hσ)
    (show 0 ≤ 2 * K by positivity)
  push_cast at h ⊢
  nlinarith only [h]

/-- Arbitrarily fine cutoffs with a uniformly bounded first effective mass
and dense late-time envelopes give the prepared continuum limit. The
strictly positive retained fraction is supplied by the first readout. -/
theorem wilson_prepared_readout_to_continuum_decay_of_first_effective_mass
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {σ b K mass : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0) (hv₀ : ∀ k, v k ≠ 0)
    (hLag : ∀ k, 1 ≤ lag k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (Real.exp (-K * a k) * corr (S k) (E k) (v k) 0 ≤ corr (S k) (E k) (v k) 1) ∧
      (∀ x ∈ D k, ⟪psi0Phys (S k) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            Real.exp (-2 * K * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_prepared_readout_to_continuum_decay_of_frequently_joint S hβ E v D lag
    hσ (Real.exp_pos _) hMass ha ha_zero hv hv₀ hLag
  exact (hJoint.and_eventually (ha_zero.eventually_lt_const hb)).mono (fun j hj => by
    refine ⟨?_, hj.1.2⟩
    have hKeep := wilson_retained_ratio_of_effective_mass_bound (S j) (hβ j) (E j)
      (v j) (hv j) (ha j) hσ.le hK hj.1.1
    have hRate : Real.exp (-2 * K * (σ + b)) ≤ Real.exp (-2 * K * (σ + a j)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (add_le_add_right hj.2.le σ)
        (show -2 * K ≤ 0 by linarith only [hK])
    have hNonneg : 0 ≤ corr (S j) (E j) (v j) 0 := by rw [corr_zero]; positivity
    exact (mul_le_mul_of_nonneg_right hRate hNonneg).trans hKeep)

/-- A lower correlator ratio from time zero to time `2 * p` supplies
the one-step bound for the packet propagated by `p` transfer steps. -/
theorem wilson_shifted_first_effective_mass_of_window
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0)
    (p : ℕ) (hp : 0 < p) (a K : ℝ)
    (hWindow : Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * corr S E v 0 ≤
      corr S E v (p+p)) :
    let u := (groundNormalizedWilsonTransfer S E ^ p) v
    Real.exp (-K * a) * corr S E u 0 ≤ corr S E u 1 := by
  dsimp only
  rw [groundNormalizedWilson_corr_pow_shift, groundNormalizedWilson_corr_pow_shift,
    Nat.add_zero, show p + 1 + p = p + p + 1 by omega]
  let m := p+p-1
  have hm : m+1 = p+p := by dsimp [m]; omega
  have h := corr_ratio_lower_after_window S hβ E v hv m
    (Real.exp_pos (-K*a)).le
  rw [hm, ← Real.exp_nat_mul] at h
  apply h
  convert hWindow using 3
  ring

private theorem groundNormalizedWilson_pow_centered
    (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) (p : ℕ) :
    ⟪psi0Phys S E, ((groundNormalizedWilsonTransfer S E) ^ p) v⟫ = 0 := by
  let T := groundNormalizedWilsonTransfer S E
  have hFix : T (psi0Phys S E) = psi0Phys S E := by
    rw [show T = E.r0⁻¹ • physTransferOpL2 S β by rfl, smul_apply,
      physTransferOpL2_psi0Phys, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]
  have hPow (n : ℕ) : (T ^ n) (psi0Phys S E) = psi0Phys S E := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hFix]
  change ⟪psi0Phys S E, (T ^ p) v⟫ = 0
  rw [← selfAdjoint_pow_symm (groundNormalizedWilsonTransfer_symm S E) p, hPow, hv]

/-- Joint positive-time windows and fixed-cutoff contraction certificates
supply the prepared temporal continuum limit along a common subsequence. -/
theorem wilson_window_readout_to_continuum_decay_of_frequently_contraction
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (r p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0)
    (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (0 < corr (S k) (E k) (v k) (r k + r k)) ∧
      (Real.exp (-K * ((p k + p k : ℕ) : ℝ) * a k) *
        corr (S k) (E k) (v k) (r k + r k) ≤
        corr (S k) (E k) (v k) (r k + (p k + p k) + r k)) ∧
      (∀ x : physSubspace (S k), ⟪psi0Phys (S k) (E k), x⟫ = 0 →
        ‖physTransferOpL2 (S k) (β k) x‖ / (E k).r0 ≤ Real.exp (-mass * a k) * ‖x‖)) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ r k) (v k))
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (u k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  obtain ⟨b, hb⟩ : ∃ b : ℝ, 0 < b := ⟨1, one_pos⟩
  let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
  let w := fun k => (T k ^ r k) (v k)
  let u := fun k => (T k ^ p k) (w k)
  obtain ⟨idx, hidx, hUsed⟩ := extraction_of_frequently_atTop
    (hJoint.and_eventually (ha_zero.eventually_lt_const hb))
  have hUse := fun k => (hUsed k).1
  have hw (k : ℕ) : ⟪psi0Phys (S k) (E k), w k⟫ = 0 :=
    groundNormalizedWilson_pow_centered (S k) (E k) (v k) (hv k) (r k)
  have hu (k : ℕ) : ⟪psi0Phys (S k) (E k), u k⟫ = 0 :=
    groundNormalizedWilson_pow_centered (S k) (E k) (w k) (hw k) (p k)
  have hWindow (k : ℕ) :
      Real.exp (-K * ((p (idx k) + p (idx k) : ℕ) : ℝ) * a (idx k)) *
        corr (S (idx k)) (E (idx k)) (w (idx k)) 0 ≤
        corr (S (idx k)) (E (idx k)) (w (idx k)) (p (idx k) + p (idx k)) := by
    dsimp only [w, T]
    rw [groundNormalizedWilson_corr_pow_shift, groundNormalizedWilson_corr_pow_shift, Nat.add_zero]
    exact (hUse k).2.1
  have hu₀ (k : ℕ) : u (idx k) ≠ 0 := by
    have hStart : 0 < corr (S (idx k)) (E (idx k)) (w (idx k)) 0 := by
      dsimp only [w, T]
      rw [groundNormalizedWilson_corr_pow_shift, Nat.add_zero]
      exact (hUse k).1
    have hPositive := (mul_pos (Real.exp_pos _) hStart).trans_le (hWindow k)
    have hNorm : ‖u (idx k)‖ ^ 2 =
        corr (S (idx k)) (E (idx k)) (w (idx k)) (p (idx k) + p (idx k)) :=
      groundNormalizedWilson_pow_norm_sq_eq_corr (S (idx k)) (E (idx k)) (w (idx k)) (p (idx k))
    rw [← hNorm] at hPositive
    intro hz
    simp [hz] at hPositive
  have hFirst (k : ℕ) :
      Real.exp (-K * a (idx k)) * corr (S (idx k)) (E (idx k)) (u (idx k)) 0 ≤
        corr (S (idx k)) (E (idx k)) (u (idx k)) 1 :=
    wilson_shifted_first_effective_mass_of_window (S (idx k)) (hβ (idx k)) (E (idx k))
      (w (idx k)) (hw (idx k)) (p (idx k)) (hp (idx k)) (a (idx k)) K (hWindow k)
  let ρ := Real.exp (-2 * K * (σ + b))
  have hKeep (k : ℕ) :
      ρ * ‖u (idx k)‖ ^ 2 ≤
      ‖(T (idx k) ^ (Nat.floor (σ / a (idx k)) + 1)) (u (idx k))‖ ^ 2 := by
    have hRetain := wilson_retained_ratio_of_effective_mass_bound (S (idx k)) (hβ (idx k))
      (E (idx k)) (u (idx k)) (hu (idx k)) (ha (idx k)) hσ.le hK (hFirst k)
    have hρ : ρ ≤ Real.exp (-2 * K * (σ + a (idx k))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (add_le_add_right (hUsed k).2.le σ)
        (show -2 * K ≤ 0 by linarith only [hK])
    have hNonneg : 0 ≤ corr (S (idx k)) (E (idx k)) (u (idx k)) 0 := by
      rw [corr_zero]
      positivity
    dsimp only [T]
    rw [groundNormalizedWilson_pow_norm_sq_eq_corr (S (idx k)) (E (idx k)) (u (idx k)),
      ← corr_zero (S (idx k)) (E (idx k)) (u (idx k))]
    exact (mul_le_mul_of_nonneg_right hρ hNonneg).trans hRetain
  obtain ⟨φ, S_cont, hRP, hφ, hConv, hDecay, hExc, hDim⟩ :=
    wilson_prepared_to_continuum_decay_of_contraction
      (fun k => S (idx k)) (fun k => hβ (idx k)) (fun k => E (idx k)) (fun k => u (idx k))
      hσ (show 0 < ρ from Real.exp_pos _) hMass (fun k => ha (idx k))
      (ha_zero.comp hidx.tendsto_atTop) (fun k => hu (idx k)) hu₀ hKeep
      (fun k => (hUse k).2.2)
  exact ⟨idx ∘ φ, S_cont, hRP, hidx.comp hφ, hConv, hDecay, hExc, hDim⟩

/-- A positive-time correlator window supplies the first effective mass
for a propagated probe on each eligible cutoff. The same eligible
cutoffs give a reflection-positive temporal continuum subsequence. -/
theorem wilson_window_readout_to_continuum_decay_of_frequently_joint
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag r p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0)
    (hLag : ∀ k, 1 ≤ lag k) (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (0 < corr (S k) (E k) (v k) (r k + r k)) ∧
      (Real.exp (-K * ((p k + p k : ℕ) : ℝ) * a k) *
        corr (S k) (E k) (v k) (r k + r k) ≤
        corr (S k) (E k) (v k) (r k + (p k + p k) + r k)) ∧
      (∀ x ∈ D k, ⟪psi0Phys (S k) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ r k) (v k))
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (u k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_window_readout_to_continuum_decay_of_frequently_contraction S hβ E v r p
    hσ hK hMass ha ha_zero hv hp
  exact hJoint.mono fun k hk =>
    ⟨hk.1, hk.2.1, fun x hx =>
      transfer_norm_le_of_dense_cofinal_corr_envelopes (S k) (hβ k) (E k) x (D k)
        (hLag k) (Real.exp_pos _).le hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2 hx⟩

open MathIR.YM.SU2WilsonPeriodicKLReadout
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth)
open MathIR.YM.SU2WilsonPurityAmplification
  (purityExcitedCap second_ratio_le_of_observed_purity_and_first_lower)
open MathIR.YM.SU2PeriodicGlueballVisibleWeight (periodicObservation)
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward (full4DPeriodicWilsonPartition)

/-- Purity and two normalized moments of any nonzero centered probe
certify a bound on the full physical transfer off the vacuum. -/
private theorem normalized_contraction_of_purity_and_canonical_reads
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (hp0 : Function.Injective S.p0) (u : physSubspace S)
    (hu : ⟪psi0Phys S E, u⟫ = 0) (huSq : 0 < ‖u‖^2) (hu₀ : u ≠ 0)
    {Q k : ℕ} [NeZero Q] [NeZero (2*Q)] (hQ : 2 ≤ Q) (hk : 1 ≤ k)
    {p b c L : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hc : 0 ≤ c) (hcb : c < b) (hcL : c < L)
    (hLag : b < (k : ℝ)*(b-c)) (hBudget : purityExcitedCap p ≤ L^Q + c^Q)
    (hPur : p ≤ full4DPeriodicWilsonPartition S β (2*Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hC₁ : L*‖u‖^2 ≤ corr S E u 1)
    (hCk : corr S E u k ≤ ‖u‖^2 * ((L-c)/(b-c) * b^k))
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  let q := physEigenval S hβ 1 / E.r0
  have hC₁Cap := MathIR.YM.SU2WilsonKLSusceptibility.first_corr_le_first_excited_ratio_mul_norm_sq
    S hβ E u hu
  have hFirst : L ≤ q := by
    apply (mul_le_mul_iff_left₀ huSq).mp
    exact hC₁.trans hC₁Cap
  have hL := hc.trans hcL.le
  have hB := hc.trans hcb.le
  have hPur' : p ≤ MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ S β (2*Q) /
      (MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ S β Q)^2 := by
    simpa only [MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ,
      MathIR.YM.SU2PeriodicAllLinksHaarBridge.wilsonZ_perLink_eq_full4DPeriodicWilsonPartition
        S _ hp0] using hPur
  have hSecond := second_ratio_le_of_observed_purity_and_first_lower S hp0 hβ E hQ
    hp hp1 hL hc hFirst hPur' hBudget
  apply MathIR.YM.SU2WilsonKLSusceptibility.transfer_norm_le_of_first_excited_ratio S hβ E v hB _ hv
  apply MathIR.YM.SU2WilsonKLSusceptibility.first_excited_ratio_le_of_scaled_window_moments
    S hβ E u hu hu₀ hc hcb hcL hSecond (k-1) _ hC₁
  · rwa [show k-1+1=k by omega]
  · rwa [show k-1+1=k by omega]

/-- A positive reference lag supplies normalization for a finite periodic
gap certificate. The input reads all come from the original bounded
mark, without a coincident-time variance measurement. -/
theorem normalized_contraction_of_shifted_periodic_reads
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (hmean : IsVacOrthoObs (groundStateMeasure E) f) (hp0 : Function.Injective S.p0)
    (r : ℕ) (hr : 0 < r) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {Q R k : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hFit : r+k+r+Q ≤ R) {p b c L : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hc : 0 ≤ c) (hcb : c < b) (hcL : c < L)
    (hLag : b < (k : ℝ)*(b-c)) (hBudget : purityExcitedCap p ≤ L^Q + c^Q)
    (hPur : p ≤ full4DPeriodicWilsonPartition S β (2*Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hReads :
      let pad := fun j => B^2 * (purityExcitedCap p)^(((R-j : ℕ) : ℝ)/(Q : ℝ))
      let start := periodicObservation S β f R ⟨r+r, by omega⟩
      let early := periodicObservation S β f R ⟨r+1+r, by omega⟩
      let late := periodicObservation S β f R ⟨r+k+r, by omega⟩
      (0 < start - pad (r+r)) ∧
      (L * (start + pad (r+r)) ≤ early - pad (r+1+r)) ∧
      (late + pad (r+k+r) ≤ (start - pad (r+r)) * ((L-c)/(b-c) * b^k)))
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  let mark := centeredMark S E f hf
  let u := (groundNormalizedWilsonTransfer S E ^ r) mark
  have hu : ⟪psi0Phys S E, u⟫ = 0 :=
    groundNormalizedWilson_pow_centered S E mark (centeredMark_orth S E f hf) r
  have hAt (j : ℕ) : corr S E u j = corr S E mark (r+j+r) :=
    groundNormalizedWilson_corr_pow_shift S E mark r j
  have hStart := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (R := R) (k := r+r) (by omega) (by omega) hp hp1 hPur
  have hEarly := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (R := R) (k := r+1+r) (by omega) (by omega) hp hp1 hPur
  have hLate := abs_periodic_sub_corr_le_of_observed_purity S E f hf hβ hmean hp0
    hB0 hB hQ (R := R) (k := r+k+r) (by omega) hFit hp hp1 hPur
  have hStartEq : corr S E mark (r+r) = ‖u‖^2 := by
    rw [← groundNormalizedWilson_pow_norm_sq_eq_corr S E mark r]
  have hLower : periodicObservation S β f R ⟨r+r, by omega⟩ -
      B^2*(purityExcitedCap p)^(((R-(r+r) : ℕ) : ℝ)/(Q : ℝ)) ≤ ‖u‖^2 := by
    rw [← hStartEq]
    linarith only [(abs_le.mp hStart).2]
  have hUpper : ‖u‖^2 ≤ periodicObservation S β f R ⟨r+r, by omega⟩ +
      B^2*(purityExcitedCap p)^(((R-(r+r) : ℕ) : ℝ)/(Q : ℝ)) := by
    rw [← hStartEq]
    linarith only [(abs_le.mp hStart).1]
  have huSq := hReads.1.trans_le hLower
  have hu₀ : u ≠ 0 := fun hz => by simp [hz] at huSq
  have hL : 0 ≤ L := hc.trans hcL.le
  have hB : 0 ≤ b := hc.trans hcb.le
  have hC₁ : L*‖u‖^2 ≤ corr S E u 1 := by
    rw [hAt]
    have h := (mul_le_mul_of_nonneg_left hUpper hL).trans hReads.2.1
    linarith only [h, (abs_le.mp hEarly).2]
  have hCk : corr S E u k ≤ ‖u‖^2 * ((L-c)/(b-c) * b^k) := by
    rw [hAt]
    have h := hReads.2.2.trans (mul_le_mul_of_nonneg_right hLower
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hcL.le) (sub_nonneg.mpr hcb.le)) (pow_nonneg hB _)))
    linarith only [h, (abs_le.mp hLate).1]
  exact normalized_contraction_of_purity_and_canonical_reads S hβ E hp0 u hu huSq hu₀
    hQ hk hp hp1 hc hcb hcL hLag hBudget hPur hC₁ hCk v hv

#print axioms normalized_contraction_of_shifted_periodic_reads

/-- The measured intervals and bare purity certificate for one spatial
cutoff, one period and one centered mark. The same padding covers each
lag used for state preparation or contraction. -/
structure PeriodicWindowCertificate
    (S : SpatialSlice) (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (a K b : ℝ) (r p : ℕ) where
  referencePeriod : ℕ
  period : ℕ
  lateLag : ℕ
  markBound : ℝ
  purityLower : ℝ
  secondCap : ℝ
  firstLower : ℝ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  padding : ℕ → ℝ
  referenceMinimum : 2 ≤ referencePeriod
  latePositive : 1 ≤ lateLag
  windowFits : r + (p+p) + r + referencePeriod ≤ period
  lateFits : lateLag + referencePeriod ≤ period
  markBoundNonneg : 0 ≤ markBound
  markBoundValid : ∀ U, |f U| ≤ markBound
  purityLowerHalf : 1/2 < purityLower
  purityLowerOne : purityLower < 1
  secondNonneg : 0 ≤ secondCap
  secondBelowTarget : secondCap < b
  secondBelowFirstLower : secondCap < firstLower
  lateSeparation : b < (lateLag : ℝ) * (b-secondCap)
  purityBudget : purityExcitedCap purityLower ≤
    firstLower^referencePeriod + secondCap^referencePeriod
  purityObserved :
    letI : NeZero referencePeriod := ⟨by omega⟩
    letI : NeZero (2*referencePeriod) := ⟨by omega⟩
    purityLower ≤ full4DPeriodicWilsonPartition S β (2*referencePeriod) /
      (full4DPeriodicWilsonPartition S β referencePeriod)^2
  endpoints : ∀ j ∈ ({1, lateLag, r+r, r+(p+p)+r} : Finset ℕ),
    letI : NeZero period := ⟨by omega⟩
    ∃ hj : j < period, lower j ≤ periodicObservation S β f period ⟨j,hj⟩ ∧
      periodicObservation S β f period ⟨j,hj⟩ ≤ upper j
  paddingValid : ∀ j ∈ ({1, lateLag, r+r, r+(p+p)+r} : Finset ℕ),
    markBound^2 * (purityExcitedCap purityLower)^
      (((period-j : ℕ) : ℝ)/(referencePeriod : ℝ)) ≤ padding j
  startPositive : 0 < lower (r+r) - padding (r+r)
  windowRatio : Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * (upper (r+r) + padding (r+r)) ≤
    lower (r+(p+p)+r) - padding (r+(p+p)+r)
  firstRead : firstLower ≤ lower 1 - padding 1
  lateRead : upper lateLag + padding lateLag ≤ (firstLower-secondCap)/(b-secondCap) * b^lateLag

private theorem PeriodicWindowCertificate.canonical_bounds
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hNorm : ‖centeredMark S E f hf‖ = 1) (hp0 : Function.Injective S.p0)
    {a K b : ℝ} {r p : ℕ} (hr : 0 < r)
    (d : PeriodicWindowCertificate S β f a K b r p) :
    (0 < corr S E (centeredMark S E f hf) (r+r)) ∧
    (Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * corr S E (centeredMark S E f hf) (r+r) ≤
      corr S E (centeredMark S E f hf) (r+(p+p)+r)) ∧
    (∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 →
      ‖physTransferOpL2 S β x‖ / E.r0 ≤ b * ‖x‖) := by
  have hQ := d.referenceMinimum
  have hFit := d.lateFits
  have hk := d.latePositive
  letI : NeZero d.referencePeriod := ⟨by omega⟩
  letI : NeZero (2*d.referencePeriod) := ⟨by omega⟩
  letI : NeZero d.period := ⟨by omega⟩
  have hWindow := canonical_window_of_periodic_readouts_and_purity S E f hf hβ
    hmean hp0 d.markBoundNonneg d.markBoundValid r p hr hQ d.windowFits
    d.purityLowerHalf d.purityLowerOne d.purityObserved d.lower d.upper d.padding
    (fun j hj => d.endpoints j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto))
    (fun j hj => d.paddingValid j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto))
    d.startPositive d.windowRatio
  refine ⟨hWindow.1, hWindow.2, fun x hx => ?_⟩
  obtain ⟨_, h₁, _⟩ := d.endpoints 1 (by simp)
  obtain ⟨_, _, hₖ⟩ := d.endpoints d.lateLag (by simp)
  have hEarly := d.firstRead.trans
    (sub_le_sub h₁ (d.paddingValid 1 (by simp)))
  have hLate := (add_le_add hₖ (d.paddingValid d.lateLag (by simp))).trans d.lateRead
  exact transfer_norm_le_of_two_periodic_reads_and_purity_budget S E f hf hβ
    hmean hNorm hp0 d.markBoundNonneg d.markBoundValid hQ hk hFit
    d.purityLowerHalf d.purityLowerOne d.secondNonneg d.secondBelowTarget d.secondBelowFirstLower
    d.lateSeparation d.purityBudget d.purityObserved hEarly hLate x hx

/-- A common cofinal family of periodic window and contraction
certificates gives the prepared temporal continuum subsequence. -/
theorem wilson_periodic_windows_to_temporal_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (f : ∀ k, BoundedMeasurableObs (SpatialConfig (S k)))
    (hf : ∀ k, IsGaugeInvariantObs (S k) (f k))
    (hInjective : ∀ k, Function.Injective (S k).p0)
    (r p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hr : ∀ k, 0 < r k) (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      IsVacOrthoObs (groundStateMeasure (E k)) (f k) ∧
      ‖centeredMark (S k) (E k) (f k) (hf k)‖ = 1 ∧
      Nonempty (PeriodicWindowCertificate
        (S k) (β k) (f k) (a k) K (Real.exp (-mass*a k)) (r k) (p k))) :
    let v := fun k => centeredMark (S k) (E k) (f k) (hf k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ r k) (v k))
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (u k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_window_readout_to_continuum_decay_of_frequently_contraction S hβ E
    (fun k => centeredMark (S k) (E k) (f k) (hf k)) r p hσ hK hMass ha ha_zero
    (fun k => centeredMark_orth (S k) (E k) (f k) (hf k)) hp
  exact hJoint.mono fun k ⟨hMean, hNorm, ⟨d⟩⟩ =>
    PeriodicWindowCertificate.canonical_bounds (S k) (hβ k) (E k) (f k) (hf k)
      hMean hNorm (hInjective k) (hr k) d

/-- A matched periodic window and shifted contraction readout share
their positive reference lag and finite-period purity allowance. -/
structure ShiftedPeriodicWindowCertificate
    (S : SpatialSlice) (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (a K b : ℝ) (r p : ℕ) where
  referencePeriod : ℕ
  period : ℕ
  lateLag : ℕ
  markBound : ℝ
  purityLower : ℝ
  secondCap : ℝ
  firstLower : ℝ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  padding : ℕ → ℝ
  referenceMinimum : 2 ≤ referencePeriod
  latePositive : 1 ≤ lateLag
  windowFits : r + (p+p) + r + referencePeriod ≤ period
  lateFits : r+lateLag+r+referencePeriod ≤ period
  markBoundNonneg : 0 ≤ markBound
  markBoundValid : ∀ U, |f U| ≤ markBound
  purityLowerHalf : 1/2 < purityLower
  purityLowerOne : purityLower < 1
  secondNonneg : 0 ≤ secondCap
  secondBelowTarget : secondCap < b
  secondBelowFirstLower : secondCap < firstLower
  lateSeparation : b < (lateLag : ℝ) * (b-secondCap)
  purityBudget : purityExcitedCap purityLower ≤
    firstLower^referencePeriod + secondCap^referencePeriod
  purityObserved :
    letI : NeZero referencePeriod := ⟨by omega⟩
    letI : NeZero (2*referencePeriod) := ⟨by omega⟩
    purityLower ≤ full4DPeriodicWilsonPartition S β (2*referencePeriod) /
      (full4DPeriodicWilsonPartition S β referencePeriod)^2
  endpoints : ∀ j ∈ ({r+1+r, r+lateLag+r, r+r, r+(p+p)+r} : Finset ℕ),
    letI : NeZero period := ⟨by omega⟩
    ∃ hj : j < period, lower j ≤ periodicObservation S β f period ⟨j,hj⟩ ∧
      periodicObservation S β f period ⟨j,hj⟩ ≤ upper j
  paddingValid : ∀ j ∈ ({r+1+r, r+lateLag+r, r+r, r+(p+p)+r} : Finset ℕ),
    markBound^2 * (purityExcitedCap purityLower)^
      (((period-j : ℕ) : ℝ)/(referencePeriod : ℝ)) ≤ padding j
  startPositive : 0 < lower (r+r) - padding (r+r)
  windowRatio : Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * (upper (r+r) + padding (r+r)) ≤
    lower (r+(p+p)+r) - padding (r+(p+p)+r)
  firstRead : firstLower * (upper (r+r) + padding (r+r)) ≤
    lower (r+1+r) - padding (r+1+r)
  lateRead : upper (r+lateLag+r) + padding (r+lateLag+r) ≤
    (lower (r+r) - padding (r+r)) * ((firstLower-secondCap)/(b-secondCap) * b^lateLag)

private theorem ShiftedPeriodicWindowCertificate.canonical_bounds
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (hmean : IsVacOrthoObs (groundStateMeasure E) f)
    (hp0 : Function.Injective S.p0)
    {a K b : ℝ} {r p : ℕ} (hr : 0 < r)
    (d : ShiftedPeriodicWindowCertificate S β f a K b r p) :
    (0 < corr S E (centeredMark S E f hf) (r+r)) ∧
    (Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * corr S E (centeredMark S E f hf) (r+r) ≤
      corr S E (centeredMark S E f hf) (r+(p+p)+r)) ∧
    (∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 →
      ‖physTransferOpL2 S β x‖ / E.r0 ≤ b * ‖x‖) := by
  have hQ := d.referenceMinimum
  have hFit := d.lateFits
  have hk := d.latePositive
  letI : NeZero d.referencePeriod := ⟨by omega⟩
  letI : NeZero (2*d.referencePeriod) := ⟨by omega⟩
  letI : NeZero d.period := ⟨by omega⟩
  have hWindow := canonical_window_of_periodic_readouts_and_purity S E f hf hβ
    hmean hp0 d.markBoundNonneg d.markBoundValid r p hr hQ d.windowFits
    d.purityLowerHalf d.purityLowerOne d.purityObserved d.lower d.upper d.padding
    (fun j hj => d.endpoints j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto))
    (fun j hj => d.paddingValid j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto))
    d.startPositive d.windowRatio
  refine ⟨hWindow.1, hWindow.2, fun x hx => ?_⟩
  obtain ⟨_, hStartLo, hStartHi⟩ := d.endpoints (r+r) (by simp)
  obtain ⟨_, hEarlyLo, _⟩ := d.endpoints (r+1+r) (by simp)
  obtain ⟨_, _, hLateHi⟩ := d.endpoints (r+d.lateLag+r) (by simp)
  have hStartPad := d.paddingValid (r+r) (by simp)
  have hEarlyPad := d.paddingValid (r+1+r) (by simp)
  have hLatePad := d.paddingValid (r+d.lateLag+r) (by simp)
  have hLow := sub_le_sub hStartLo hStartPad
  have hHigh := add_le_add hStartHi hStartPad
  have hL := d.secondNonneg.trans d.secondBelowFirstLower.le
  have hb := d.secondNonneg.trans d.secondBelowTarget.le
  have hCoeff := mul_nonneg
    (div_nonneg (sub_nonneg.mpr d.secondBelowFirstLower.le) (sub_nonneg.mpr d.secondBelowTarget.le))
    (pow_nonneg hb d.lateLag)
  refine normalized_contraction_of_shifted_periodic_reads S hβ E f hf hmean hp0 r hr
    d.markBoundNonneg d.markBoundValid hQ hk hFit d.purityLowerHalf d.purityLowerOne
    d.secondNonneg d.secondBelowTarget d.secondBelowFirstLower d.lateSeparation
    d.purityBudget d.purityObserved ?_ x hx
  exact ⟨d.startPositive.trans_le hLow,
    ((mul_le_mul_of_nonneg_left hHigh hL).trans d.firstRead).trans
      (sub_le_sub hEarlyLo hEarlyPad),
    ((add_le_add hLateHi hLatePad).trans d.lateRead).trans
      (mul_le_mul_of_nonneg_right hLow hCoeff)⟩

/-- A common cofinal family of positive-lag periodic certificates
gives the prepared temporal continuum limit without coincident-time
normalization of the mark. -/
theorem wilson_positive_lag_windows_to_temporal_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (f : ∀ k, BoundedMeasurableObs (SpatialConfig (S k)))
    (hf : ∀ k, IsGaugeInvariantObs (S k) (f k))
    (hInjective : ∀ k, Function.Injective (S k).p0)
    (r p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hr : ∀ k, 0 < r k) (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      IsVacOrthoObs (groundStateMeasure (E k)) (f k) ∧
      Nonempty (ShiftedPeriodicWindowCertificate
        (S k) (β k) (f k) (a k) K (Real.exp (-mass*a k)) (r k) (p k))) :
    let v := fun k => centeredMark (S k) (E k) (f k) (hf k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ r k) (v k))
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (u k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_window_readout_to_continuum_decay_of_frequently_contraction S hβ E
    (fun k => centeredMark (S k) (E k) (f k) (hf k)) r p hσ hK hMass ha ha_zero
    (fun k => centeredMark_orth (S k) (E k) (f k) (hf k)) hp
  exact hJoint.mono fun k ⟨hMean, ⟨d⟩⟩ =>
    ShiftedPeriodicWindowCertificate.canonical_bounds (S k) (hβ k) (E k) (f k) (hf k)
      hMean (hInjective k) (hr k) d

open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2PeriodicGlueballCanonicalMoments
open MathIR.YM.SU2CenteredPlaquetteHankel (stationaryMoment)
open MathIR.YM.CanonicalTwoTimeWindow (canonCorr)
open MathIR.YM.WilsonTimeMomentCertificate (canonCorr_groundState_eq_doob)
open MathIR.YM.SU2WilsonSameMarkThermal (abs_allLinksCorrelation_sub_doobMoment_le)

/-- Applying one minus the normalized transfer to the marked vacuum
annihilates the vacuum component without measuring the vacuum mean. -/
noncomputable def wilsonDifferenceState (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) : physSubspace S :=
  let x := sliceMulPhysOp S f hf (psi0Phys S E)
  x - groundNormalizedWilsonTransfer S E x

theorem wilsonDifferenceState_centered (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) :
    ⟪psi0Phys S E, wilsonDifferenceState S E f hf⟫ = 0 := by
  have hVac : groundNormalizedWilsonTransfer S E (psi0Phys S E) = psi0Phys S E := by
    rw [groundNormalizedWilsonTransfer, smul_apply, physTransferOpL2_psi0Phys,
      smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]
  rw [wilsonDifferenceState, inner_sub_right, ← groundNormalizedWilsonTransfer_symm S E,
    hVac, sub_self]

private theorem corr_marked_vacuum_eq_stationaryMoment (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (k : ℕ) :
    corr S E (sliceMulPhysOp S f hf (psi0Phys S E)) k = stationaryMoment S E f k := by
  rw [stationaryMoment, ← canonCorr_groundState_eq_doob, corr]
  unfold canonCorr
  rw [← obsToL2_inner, obsToL2_norm_pow S E, ← marked_groundState_eq_Lp S E f hf,
    ← physTransferOpL2_pow_coe, inner_smul_right, Submodule.coe_inner]

/-- The second difference of uncentered stationary moments is the
canonical centered autocorrelation of the difference state. -/
theorem corr_wilsonDifferenceState_eq_second_difference (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : IsGaugeInvariantObs S f) (k : ℕ) :
    corr S E (wilsonDifferenceState S E f hf) k =
      stationaryMoment S E f k - 2 * stationaryMoment S E f (k+1) +
        stationaryMoment S E f (k+2) := by
  let x := sliceMulPhysOp S f hf (psi0Phys S E)
  let T := groundNormalizedWilsonTransfer S E
  have hPow (n : ℕ) : (T^n) (T x) = (T^(n+1)) x := by
    rw [pow_succ, mul_apply_eq_comp]
  have hLeft (n : ℕ) : ⟪T x, (T^n) x⟫ = corr S E x (n+1) := by
    rw [groundNormalizedWilsonTransfer_symm S E]
    change ⟪x, T ((T^n) x)⟫ = _
    rw [← mul_apply_eq_comp, ← pow_succ', groundNormalizedWilsonCorr_eq]
  rw [← groundNormalizedWilsonCorr_eq, wilsonDifferenceState]
  change ⟪x-T x, (T^k) (x-T x)⟫ = _
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hPow,
    groundNormalizedWilsonCorr_eq, groundNormalizedWilsonCorr_eq, hLeft, hLeft]
  simp only [x, corr_marked_vacuum_eq_stationaryMoment]
  ring

/-- A finite periodic second difference of the raw mark gives a
purity-padded reading of the same centered difference state. -/
theorem abs_periodic_second_difference_sub_corr_le_of_purity
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (hp0 : Function.Injective S.p0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ U, |f U| ≤ B)
    {Q R k : ℕ} [NeZero Q] [NeZero (2*Q)] [NeZero R] (hQ : 2 ≤ Q)
    (hk : 1 ≤ k) (hfit : k+2+Q ≤ R) {p : ℝ} (hp : 1/2 < p) (hp1 : p < 1)
    (hpur : p ≤ full4DPeriodicWilsonPartition S β (2*Q) /
      (full4DPeriodicWilsonPartition S β Q)^2) :
    let pad := fun j => B^2 * (purityExcitedCap p)^(((R-j : ℕ) : ℝ)/(Q : ℝ))
    |periodicObservation S β f R ⟨k, by omega⟩ -
      2 * periodicObservation S β f R ⟨k+1, by omega⟩ +
      periodicObservation S β f R ⟨k+2, by omega⟩ -
      corr S E (wilsonDifferenceState S E f hf) k| ≤ pad k + 2*pad (k+1) + pad (k+2) := by
  dsimp only
  have hErr (j : ℕ) (hj : 1 ≤ j) (hjr : j+Q ≤ R) :
      |periodicObservation S β f R ⟨j, by omega⟩ - stationaryMoment S E f j| ≤
        B^2 * (purityExcitedCap p)^(((R-j : ℕ) : ℝ)/(Q : ℝ)) := by
    exact (abs_allLinksCorrelation_sub_doobMoment_le S hβ E f hf hB0 hB
      hj (by omega : j+2 ≤ R)).trans
      (thermalBudget_le_of_observed_purity S E hβ hp0 hQ
        (by omega : Q ≤ R-j) hp hp1 hpur)
  obtain ⟨h₀lo, h₀hi⟩ := abs_le.mp (hErr k hk (by omega))
  obtain ⟨h₁lo, h₁hi⟩ := abs_le.mp (hErr (k+1) (by omega) (by omega))
  obtain ⟨h₂lo, h₂hi⟩ := abs_le.mp (hErr (k+2) (by omega) hfit)
  rw [corr_wilsonDifferenceState_eq_second_difference]
  exact abs_le.mpr ⟨by linarith only [h₀lo, h₁hi, h₂lo],
    by linarith only [h₀hi, h₁lo, h₂hi]⟩

/-- A single cutoff supplies interval reads of the raw second differences
at the preparation and contraction lags, all at the same period. -/
structure RawStencilWindowCertificate
    (S : SpatialSlice) (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (a K b : ℝ) (r p : ℕ) where
  referencePeriod : ℕ
  period : ℕ
  lateLag : ℕ
  markBound : ℝ
  purityLower : ℝ
  secondCap : ℝ
  firstLower : ℝ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  padding : ℕ → ℝ
  referenceMinimum : 2 ≤ referencePeriod
  latePositive : 1 ≤ lateLag
  windowFits : r+(p+p)+r+2+referencePeriod ≤ period
  markBoundNonneg : 0 ≤ markBound
  markBoundValid : ∀ U, |f U| ≤ markBound
  purityLowerHalf : 1/2 < purityLower
  purityLowerOne : purityLower < 1
  secondNonneg : 0 ≤ secondCap
  secondBelowTarget : secondCap < b
  secondBelowFirstLower : secondCap < firstLower
  lateSeparation : b < (lateLag : ℝ) * (b-secondCap)
  purityBudget : purityExcitedCap purityLower ≤
    firstLower^referencePeriod + secondCap^referencePeriod
  purityObserved :
    letI : NeZero referencePeriod := ⟨by omega⟩
    letI : NeZero (2*referencePeriod) := ⟨by omega⟩
    purityLower ≤ full4DPeriodicWilsonPartition S β (2*referencePeriod) /
      (full4DPeriodicWilsonPartition S β referencePeriod)^2
  endpoints : ∀ j ∈ ({r+1+r, r+lateLag+r, r+r, r+(p+p)+r} : Finset ℕ),
    letI : NeZero period := ⟨by omega⟩
    ∃ hj : j+2+referencePeriod ≤ period,
      let read := periodicObservation S β f period ⟨j, by omega⟩ -
        2 * periodicObservation S β f period ⟨j+1, by omega⟩ +
        periodicObservation S β f period ⟨j+2, by omega⟩
      lower j ≤ read ∧ read ≤ upper j
  paddingValid : ∀ j ∈ ({r+1+r, r+lateLag+r, r+r, r+(p+p)+r} : Finset ℕ),
    let pad := fun i => markBound^2 * (purityExcitedCap purityLower)^
      (((period-i : ℕ) : ℝ)/(referencePeriod : ℝ))
    pad j + 2*pad (j+1) + pad (j+2) ≤ padding j
  startPositive : 0 < lower (r+r) - padding (r+r)
  windowRatio : Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * (upper (r+r) + padding (r+r)) ≤
    lower (r+(p+p)+r) - padding (r+(p+p)+r)
  firstRead : firstLower * (upper (r+r) + padding (r+r)) ≤
    lower (r+1+r) - padding (r+1+r)
  lateRead : upper (r+lateLag+r) + padding (r+lateLag+r) ≤
    (lower (r+r) - padding (r+r)) * ((firstLower-secondCap)/(b-secondCap) * b^lateLag)

private theorem RawStencilWindowCertificate.canonical_bounds
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (hp0 : Function.Injective S.p0)
    {a K b : ℝ} {r p : ℕ} (hr : 0 < r)
    (d : RawStencilWindowCertificate S β f a K b r p) :
    let mark := wilsonDifferenceState S E f hf
    (0 < corr S E mark (r+r)) ∧
    (Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * corr S E mark (r+r) ≤
      corr S E mark (r+(p+p)+r)) ∧
    (∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 →
      ‖physTransferOpL2 S β x‖ / E.r0 ≤ b * ‖x‖) := by
  let mark := wilsonDifferenceState S E f hf
  have hQ := d.referenceMinimum
  have hR := d.windowFits
  letI : NeZero d.referencePeriod := ⟨by omega⟩
  letI : NeZero (2*d.referencePeriod) := ⟨by omega⟩
  letI : NeZero d.period := ⟨by omega⟩
  have hBounds (j : ℕ) (hj : j ∈ ({r+1+r, r+d.lateLag+r, r+r, r+(p+p)+r} : Finset ℕ)) :
      d.lower j - d.padding j ≤ corr S E mark j ∧
      corr S E mark j ≤ d.upper j + d.padding j := by
    obtain ⟨hFit, hLo, hHi⟩ := d.endpoints j hj
    have hPositive : 1 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h|h|h|h <;> omega
    have hErr := abs_periodic_second_difference_sub_corr_le_of_purity S hβ E f hf hp0
      d.markBoundNonneg d.markBoundValid hQ hPositive hFit d.purityLowerHalf
      d.purityLowerOne d.purityObserved
    have hPad := d.paddingValid j hj
    obtain ⟨hNeg, hPos⟩ := abs_le.mp (hErr.trans hPad)
    change _ ≤ corr S E (wilsonDifferenceState S E f hf) j ∧ _
    exact ⟨by linarith only [hLo, hPos], by linarith only [hHi, hNeg]⟩
  have hStart := hBounds (r+r) (by simp)
  have hEnd := hBounds (r+(p+p)+r) (by simp)
  have hEarly := hBounds (r+1+r) (by simp)
  have hLate := hBounds (r+d.lateLag+r) (by simp)
  refine ⟨d.startPositive.trans_le hStart.1, ?_, fun x hx => ?_⟩
  · exact ((mul_le_mul_of_nonneg_left hStart.2 (Real.exp_pos _).le).trans
      d.windowRatio).trans hEnd.1
  let u := (groundNormalizedWilsonTransfer S E ^ r) mark
  have hu : ⟪psi0Phys S E, u⟫ = 0 :=
    groundNormalizedWilson_pow_centered S E mark (wilsonDifferenceState_centered S E f hf) r
  have hNorm : ‖u‖^2 = corr S E mark (r+r) :=
    groundNormalizedWilson_pow_norm_sq_eq_corr S E mark r
  have huSq : 0 < ‖u‖^2 := hNorm.symm ▸ d.startPositive.trans_le hStart.1
  have hu₀ : u ≠ 0 := fun hz => by simp [hz] at huSq
  have hAt (j : ℕ) : corr S E u j = corr S E mark (r+j+r) :=
    groundNormalizedWilson_corr_pow_shift S E mark r j
  have hL := d.secondNonneg.trans d.secondBelowFirstLower.le
  have hb := d.secondNonneg.trans d.secondBelowTarget.le
  have hCoeff := mul_nonneg
    (div_nonneg (sub_nonneg.mpr d.secondBelowFirstLower.le) (sub_nonneg.mpr d.secondBelowTarget.le))
    (pow_nonneg hb d.lateLag)
  refine normalized_contraction_of_purity_and_canonical_reads S hβ E hp0 u hu huSq hu₀
    hQ d.latePositive d.purityLowerHalf d.purityLowerOne d.secondNonneg d.secondBelowTarget
    d.secondBelowFirstLower d.lateSeparation d.purityBudget d.purityObserved ?_ ?_ x hx
  · rw [hNorm, hAt]
    exact ((mul_le_mul_of_nonneg_left hStart.2 hL).trans d.firstRead).trans hEarly.1
  · rw [hNorm, hAt]
    exact (hLate.2.trans d.lateRead).trans (mul_le_mul_of_nonneg_right hStart.1 hCoeff)

/-- Matched raw correlator stencils prepare the temporal continuum
subsequence and certify its decay using no vacuum-mean measurement. -/
theorem wilson_raw_stencil_windows_to_temporal_continuum_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (f : ∀ k, BoundedMeasurableObs (SpatialConfig (S k)))
    (hf : ∀ k, IsGaugeInvariantObs (S k) (f k))
    (hInjective : ∀ k, Function.Injective (S k).p0)
    (r p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hr : ∀ k, 0 < r k) (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      Nonempty (RawStencilWindowCertificate
        (S k) (β k) (f k) (a k) K (Real.exp (-mass*a k)) (r k) (p k))) :
    let v := fun k => wilsonDifferenceState (S k) (E k) (f k) (hf k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ r k) (v k))
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (u k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_window_readout_to_continuum_decay_of_frequently_contraction S hβ E
    (fun k => wilsonDifferenceState (S k) (E k) (f k) (hf k)) r p hσ hK hMass ha ha_zero
    (fun k => wilsonDifferenceState_centered (S k) (E k) (f k) (hf k)) hp
  exact hJoint.mono fun k ⟨d⟩ =>
    RawStencilWindowCertificate.canonical_bounds (S k) (hβ k) (E k) (f k) (hf k)
      (hInjective k) (hr k) d

open MathIR.YM.SU2PeriodicGlueballVisibleWeight (scaled_periodic_eq_perNum)
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (Zth)
open MathIR.YM.BridgeTwoPeriodicFirstDifference (coef perNum_eq_tsum_pair)

/-- The second difference of a same-mark periodic correlator at interior lags. -/
noncomputable def periodicSecondDifference (S : SpatialSlice) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (R j : ℕ) [NeZero R]
    (hj : j+2 < R) : ℝ :=
  periodicObservation S β f R ⟨j, by omega⟩ -
    2 * periodicObservation S β f R ⟨j+1, by omega⟩ +
    periodicObservation S β f R ⟨j+2, hj⟩

/-- The exact finite torus second differences form a positive moment
quadratic form. Both signs of thermal transition energy contribute with
a squared factor, so no purity or vacuum limit is needed. -/
theorem periodicSecondDifference_quadratic_nonneg
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hfit : k+4 < R) (a b : ℝ) :
    0 ≤ a^2 * periodicSecondDifference S β f R k (by omega) +
      (2*a*b) * periodicSecondDifference S β f R (k+1) (by omega) +
      b^2 * periodicSecondDifference S β f R (k+2) (by omega) := by
  let e := physExcitationEnergy S hβ E
  let w := sliceMulWeights S hβ f hf
  let Z := Zth e R
  let c := coef e w (R : ℝ)
  let ω := MathIR.YM.BridgeTwoPeriodicFirstDifference.omega e
  let z := fun i => Real.exp (-ω i)
  let term := fun (j : ℕ) i => c i * Real.exp (-((j : ℝ) * ω i))
  have hR : 2 ≤ R := by omega
  have hZ : 0 < Z := zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E R hR).2.2
  have hSum (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j < R) : Summable (term j) := by
    have hcast : (j : ℝ) + 1 ≤ R := by exact_mod_cast (show j+1 ≤ R by omega)
    exact sliceMul_df_summable_interior S hβ E f hf hR (by exact_mod_cast h₁) (by linarith)
  have hMoment (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j < R) :
      Z * periodicObservation S β f R ⟨j,h₂⟩ = ∑' i, term j i :=
    (scaled_periodic_eq_perNum S hβ E f hf h₁ (by omega)).trans
      (perNum_eq_tsum_pair e w (hSum j h₁ h₂))
  have hSucc (j : ℕ) (i : physPosIdx S hβ × physPosIdx S hβ) :
      term (j+1) i = term j i * z i := by
    dsimp only [term, z]
    rw [Nat.cast_add, Nat.cast_one, show -(((j : ℝ)+1)*ω i) = -((j : ℝ)*ω i) + -ω i by ring,
      Real.exp_add, mul_assoc]
  let diff := fun (j : ℕ) i => term j i - 2 * term (j+1) i + term (j+2) i
  have hDiff (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j+2 < R) : Summable (diff j) :=
    ((hSum j h₁ (by omega)).sub ((hSum (j+1) (by omega) (by omega)).mul_left 2)).add
      (hSum (j+2) (by omega) h₂)
  have hFactor (j : ℕ) (i : physPosIdx S hβ × physPosIdx S hβ) :
      diff j i = term j i * (1-z i)^2 := by
    dsimp only [diff]
    rw [show j+2=j+1+1 by omega, hSucc (j+1), hSucc j]
    ring
  have hRead (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j+2 < R) :
      Z * periodicSecondDifference S β f R j h₂ = ∑' i, diff j i := by
    unfold periodicSecondDifference
    rw [mul_add, mul_sub, mul_left_comm Z 2, hMoment j h₁ (by omega),
      hMoment (j+1) (by omega) (by omega), hMoment (j+2) (by omega) h₂]
    rw [← tsum_mul_left, ← (hSum j h₁ (by omega)).tsum_sub
      ((hSum (j+1) (by omega) (by omega)).mul_left 2),
      ← ((hSum j h₁ (by omega)).sub ((hSum (j+1) (by omega) (by omega)).mul_left 2)).tsum_add
        (hSum (j+2) (by omega) h₂)]
  have hD₀ := (hDiff k hk (by omega)).mul_left (a^2)
  have hD₁ := (hDiff (k+1) (by omega) (by omega)).mul_left (2*a*b)
  have hD₂ := (hDiff (k+2) (by omega) hfit).mul_left (b^2)
  apply nonneg_of_mul_nonneg_right _ hZ
  rw [mul_add, mul_add, mul_left_comm Z (a^2), mul_left_comm Z (2*a*b),
    mul_left_comm Z (b^2), hRead k hk (by omega), hRead (k+1) (by omega) (by omega),
    hRead (k+2) (by omega) hfit, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← hD₀.tsum_add hD₁, ← (hD₀.add hD₁).tsum_add hD₂]
  apply tsum_nonneg
  intro i
  simp only [hFactor, show k+2=k+1+1 by omega, hSucc (k+1), hSucc k]
  have ht : 0 ≤ term k i := by
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (Real.exp_pos _).le
  calc
    _ = term k i * (1-z i)^2 * (a+b*z i)^2 := by ring
    _ ≥ 0 := mul_nonneg (mul_nonneg ht (sq_nonneg _)) (sq_nonneg _)

/-- Five consecutive interior raw moments obey a determinant inequality
on the exact finite torus, without a thermal correction or centering. -/
theorem periodicSecondDifference_hankel_nonneg
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {R k : ℕ} [NeZero R] (hk : 1 ≤ k) (hfit : k+4 < R) :
    let x := periodicSecondDifference S β f R k (by omega)
    let y := periodicSecondDifference S β f R (k+1) (by omega)
    let z := periodicSecondDifference S β f R (k+2) (by omega)
    0 ≤ x*z-y^2 := by
  intro x y z
  have h (t : ℝ) : 0 ≤ z * (t*t) + (2*y)*t + x := by
    have hq := periodicSecondDifference_quadratic_nonneg S hβ E f hf hk hfit 1 t
    change 0 ≤ (1 : ℝ)^2*x + (2*1*t)*y + t^2*z at hq
    nlinarith only [hq]
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith only [hd]

open MathIR.YM.SU2WilsonPurityAmplification (allLinksZ_excZ_rpow_le_of_observed_purity)
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (excZ)

/-- A sufficiently high matched partition purity controls the largest
excited transfer eigenvalue with no marked spectral readout. -/
theorem normalized_contraction_of_partition_purity
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (hp0 : Function.Injective S.p0) {Q : ℕ} [NeZero Q] [NeZero (2*Q)]
    (hQ : 2 ≤ Q) {P b : ℝ} (hP : 1/2 < P) (hP₁ : P < 1) (hb : 0 ≤ b)
    (hPur : P ≤ full4DPeriodicWilsonPartition S β (2*Q) /
      (full4DPeriodicWilsonPartition S β Q)^2)
    (hThreshold : purityExcitedCap P ≤ b^Q)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  classical
  apply MathIR.YM.SU2WilsonKLSusceptibility.transfer_norm_le_of_first_excited_ratio
    S hβ E v hb _ hv
  rcases ((physTransferOpL2_spectral S hβ).1 1).eq_or_lt with hzero | hpos
  · simpa only [← hzero, zero_div] using hb
  let j₀ := physZeroIdx S hβ E
  let j₁ : physPosIdx S hβ := ⟨1,hpos⟩
  let e := physExcitationEnergy S hβ E
  let x := fun j : physPosIdx S hβ => if j = j₀ then 0 else Real.exp (-((Q : ℝ) * e j))
  have hx (j : physPosIdx S hβ) : 0 ≤ x j := by
    dsimp only [x]
    split <;> positivity
  have hSum : Summable x := by
    refine (physZth_eq_normalized_seamGauge S hβ E Q hQ).1.of_nonneg_of_le hx ?_
    intro j
    dsimp only [x, e]
    split <;> [positivity; exact le_rfl]
  have h10 : j₁ ≠ j₀ := fun h => (by decide : (1 : ℕ) ≠ 0) (congrArg Subtype.val h)
  have hTerm : x j₁ = (physEigenval S hβ 1 / E.r0)^Q := by
    simp only [x, if_neg h10, e, physExcitationEnergy]
    change Real.exp (-((Q : ℝ) * -Real.log (physEigenval S hβ 1 / E.r0))) = _
    rw [show -((Q : ℝ) * -Real.log (physEigenval S hβ 1 / E.r0)) =
      Real.log (physEigenval S hβ 1 / E.r0) * (Q : ℝ) by ring,
      Real.exp_mul, Real.exp_log (div_pos hpos E.r0_pos), Real.rpow_natCast]
  have hFirst := hSum.sum_le_tsum ({j₁} : Finset (physPosIdx S hβ)) (fun j _ => hx j)
  rw [Finset.sum_singleton, hTerm] at hFirst
  have hPur' : P ≤ MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ S β (2*Q) /
      (MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ S β Q)^2 := by
    simpa only [MathIR.YM.SU2PeriodicPartitionPurity.allLinksZ,
      MathIR.YM.SU2PeriodicAllLinksHaarBridge.wilsonZ_perLink_eq_full4DPeriodicWilsonPartition
        S _ hp0] using hPur
  have hExc := allLinksZ_excZ_rpow_le_of_observed_purity S hp0 hβ E hQ
    (T := Q) le_rfl hP hP₁ hPur'
  rw [div_self (by exact_mod_cast (show Q ≠ 0 by omega) : (Q : ℝ) ≠ 0),
    Real.rpow_one] at hExc
  exact (pow_le_pow_iff_left₀ (div_nonneg hpos.le E.r0_pos.le) hb (by omega : Q ≠ 0)).mp
    (hFirst.trans (hExc.trans hThreshold))

/-- Two positive-lag raw stencils prepare the excited state. The matched
unmarked partition ratio independently supplies the full-sector contraction. -/
structure RawPurityPreparationCertificate
    (S : SpatialSlice) (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S))
    (a K b : ℝ) (r p : ℕ) where
  referencePeriod : ℕ
  period : ℕ
  markBound : ℝ
  purityLower : ℝ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  padding : ℕ → ℝ
  referenceMinimum : 2 ≤ referencePeriod
  windowFits : r+(p+p)+r+2+referencePeriod ≤ period
  markBoundNonneg : 0 ≤ markBound
  markBoundValid : ∀ U, |f U| ≤ markBound
  purityLowerHalf : 1/2 < purityLower
  purityLowerOne : purityLower < 1
  purityThreshold : purityExcitedCap purityLower ≤ b^referencePeriod
  purityObserved :
    letI : NeZero referencePeriod := ⟨by omega⟩
    letI : NeZero (2*referencePeriod) := ⟨by omega⟩
    purityLower ≤ full4DPeriodicWilsonPartition S β (2*referencePeriod) /
      (full4DPeriodicWilsonPartition S β referencePeriod)^2
  endpoints : ∀ j ∈ ({r+r, r+(p+p)+r} : Finset ℕ),
    letI : NeZero period := ⟨by omega⟩
    ∃ h : j+2+referencePeriod ≤ period,
      lower j ≤ periodicSecondDifference S β f period j (by omega) ∧
      periodicSecondDifference S β f period j (by omega) ≤ upper j
  paddingValid : ∀ j ∈ ({r+r, r+(p+p)+r} : Finset ℕ),
    let pad := fun i => markBound^2 * (purityExcitedCap purityLower)^
      (((period-i : ℕ) : ℝ)/(referencePeriod : ℝ))
    pad j + 2*pad (j+1) + pad (j+2) ≤ padding j
  startPositive : 0 < lower (r+r) - padding (r+r)
  windowRatio : Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * (upper (r+r) + padding (r+r)) ≤
    lower (r+(p+p)+r) - padding (r+(p+p)+r)

private theorem RawPurityPreparationCertificate.canonical_bounds
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    (hp0 : Function.Injective S.p0)
    {a K b : ℝ} {r p : ℕ} (hr : 0 < r) (hb : 0 ≤ b)
    (d : RawPurityPreparationCertificate S β f a K b r p) :
    let mark := wilsonDifferenceState S E f hf
    (0 < corr S E mark (r+r)) ∧
    (Real.exp (-K * ((p+p : ℕ) : ℝ) * a) * corr S E mark (r+r) ≤
      corr S E mark (r+(p+p)+r)) ∧
    (∀ x : physSubspace S, ⟪psi0Phys S E, x⟫ = 0 →
      ‖physTransferOpL2 S β x‖ / E.r0 ≤ b * ‖x‖) := by
  let mark := wilsonDifferenceState S E f hf
  have hQ := d.referenceMinimum
  have hR := d.windowFits
  letI : NeZero d.referencePeriod := ⟨by omega⟩
  letI : NeZero (2*d.referencePeriod) := ⟨by omega⟩
  letI : NeZero d.period := ⟨by omega⟩
  have hBounds (j : ℕ) (hj : j ∈ ({r+r, r+(p+p)+r} : Finset ℕ)) :
      d.lower j - d.padding j ≤ corr S E mark j ∧
      corr S E mark j ≤ d.upper j + d.padding j := by
    obtain ⟨hFit, hLo, hHi⟩ := d.endpoints j hj
    have hPositive : 1 ≤ j := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with h|h <;> omega
    have hErr := abs_periodic_second_difference_sub_corr_le_of_purity S hβ E f hf hp0
      d.markBoundNonneg d.markBoundValid hQ hPositive hFit d.purityLowerHalf
      d.purityLowerOne d.purityObserved
    obtain ⟨hNeg, hPos⟩ := abs_le.mp (hErr.trans (d.paddingValid j hj))
    dsimp only [periodicSecondDifference] at hLo hHi
    change _ ≤ corr S E (wilsonDifferenceState S E f hf) j ∧ _
    exact ⟨by linarith only [hLo, hPos], by linarith only [hHi, hNeg]⟩
  have hStart := hBounds (r+r) (by simp)
  have hEnd := hBounds (r+(p+p)+r) (by simp)
  refine ⟨d.startPositive.trans_le hStart.1, ?_, ?_⟩
  · exact ((mul_le_mul_of_nonneg_left hStart.2 (Real.exp_pos _).le).trans
      d.windowRatio).trans hEnd.1
  · exact normalized_contraction_of_partition_purity S hβ E hp0 hQ d.purityLowerHalf
      d.purityLowerOne hb d.purityObserved d.purityThreshold

/-- Raw positive-lag preparation and a sufficiently high partition purity
on a common cofinal family certify the prepared temporal continuum decay. -/
theorem wilson_raw_preparation_and_partition_purity_to_temporal_decay
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k))
    (f : ∀ k, BoundedMeasurableObs (SpatialConfig (S k)))
    (hf : ∀ k, IsGaugeInvariantObs (S k) (f k))
    (hInjective : ∀ k, Function.Injective (S k).p0)
    (r p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hr : ∀ k, 0 < r k) (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      Nonempty (RawPurityPreparationCertificate
        (S k) (β k) (f k) (a k) K (Real.exp (-mass*a k)) (r k) (p k))) :
    let v := fun k => wilsonDifferenceState (S k) (E k) (f k) (hf k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ r k) (v k))
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (u k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_window_readout_to_continuum_decay_of_frequently_contraction S hβ E
    (fun k => wilsonDifferenceState (S k) (E k) (f k) (hf k)) r p hσ hK hMass ha ha_zero
    (fun k => wilsonDifferenceState_centered (S k) (E k) (f k) (hf k)) hp
  exact hJoint.mono fun k ⟨d⟩ =>
    RawPurityPreparationCertificate.canonical_bounds (S k) (hβ k) (E k) (f k) (hf k)
      (hInjective k) (hr k) (Real.exp_pos _).le d

open MathIR.YM.SU2PeriodicCylinderClusterLift (spatialTorus3D_p0_injective)
open MathIR.YM.SU2PeriodicPlaquetteConcentration
  (periodicMeanDefect log_partition_sub_periodRatio_mul_log_partition)
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward (full4DPeriodicWilsonPartition_pos)
open MathIR.YM.ThermalPartitionPurity (twoLevelPurity)

/-- The same-box partition-ratio threshold is an upper bound on the
coupling integral of the matched mean plaquette defects. -/
theorem partition_purity_iff_integrated_mean_defect
    (L Q : ℕ) [NeZero L] [NeZero Q] [NeZero (2*Q)] (β : ℝ)
    {P : ℝ} (hP : 0 < P) :
    P ≤ full4DPeriodicWilsonPartition (spatialTorus3D L) β (2*Q) /
        (full4DPeriodicWilsonPartition (spatialTorus3D L) β Q)^2 ↔
    (12 * (Q : ℝ) * (L : ℝ)^3) *
        (∫ t in (0 : ℝ)..β, periodicMeanDefect L (2*Q) t - periodicMeanDefect L Q t)
      ≤ -Real.log P := by
  let S := spatialTorus3D L
  let Z := fun (n : ℕ) [NeZero n] => full4DPeriodicWilsonPartition S β n
  have hZ (n : ℕ) [NeZero n] : 0 < Z n :=
    full4DPeriodicWilsonPartition_pos S β n
  have hq : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hRatio := log_partition_sub_periodRatio_mul_log_partition L (2*Q) Q β
  have hCast : ((2*Q : ℕ) : ℝ) / (Q : ℝ) = 2 := by
    push_cast
    exact mul_div_cancel_right₀ 2 hq
  have hIntegral :
      (∫ t in (0 : ℝ)..β, periodicMeanDefect L Q t - periodicMeanDefect L (2*Q) t) =
        -(∫ t in (0 : ℝ)..β, periodicMeanDefect L (2*Q) t - periodicMeanDefect L Q t) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hCast, hIntegral] at hRatio
  change P ≤ Z (2*Q) / (Z Q)^2 ↔ _
  rw [← Real.log_le_log_iff hP (div_pos (hZ _) (pow_pos (hZ _) _)),
    Real.log_div (hZ _).ne' (pow_ne_zero _ (hZ _).ne'), Real.log_pow]
  change Real.log P ≤ Real.log (Z (2*Q)) - 2 * Real.log (Z Q) ↔ _
  change Real.log (Z (2*Q)) - 2 * Real.log (Z Q) =
    (6 * ((((2*Q : ℕ) : ℝ)) * (L : ℝ)^3)) *
      -(∫ t in (0 : ℝ)..β, periodicMeanDefect L (2*Q) t - periodicMeanDefect L Q t) at hRatio
  rw [hRatio]
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

private theorem purityExcitedCap_twoLevelPurity {x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    purityExcitedCap (twoLevelPurity x) = x := by
  have hplus : 0 < 1+x := by positivity
  have harg : 2 * twoLevelPurity x - 1 = ((1-x)/(1+x))^2 := by
    unfold twoLevelPurity
    field_simp
    ring
  have hRoot : Real.sqrt (2 * twoLevelPurity x - 1) = (1-x)/(1+x) := by
    rw [harg, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hx₁.le) hplus.le)]
  rw [purityExcitedCap, hRoot, twoLevelPurity]
  have hden : 0 < (1+x^2)/(1+x)^2+(1-x)/(1+x) := by positivity
  apply (div_eq_iff hden.ne').2
  field_simp
  ring

/-- A certified integral of the same-box mean plaquette defects at
periods Q and 2Q proves contraction on the full vacuum-orthogonal space. -/
theorem normalized_contraction_of_integrated_mean_defect
    (L Q : ℕ) [NeZero L] [NeZero Q] [NeZero (2*Q)]
    {β : ℝ} (hβ : 0 ≤ β) (hQ : 2 ≤ Q)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1)
    (hDefect : (12 * (Q : ℝ) * (L : ℝ)^3) *
        (∫ t in (0 : ℝ)..β, periodicMeanDefect L (2*Q) t - periodicMeanDefect L Q t)
      ≤ -Real.log (twoLevelPurity (b^Q)))
    (v : physSubspace (spatialTorus3D L)) (hv : ⟪psi0Phys (spatialTorus3D L) E, v⟫ = 0) :
    ‖physTransferOpL2 (spatialTorus3D L) β v‖ / E.r0 ≤ b * ‖v‖ := by
  let x := b^Q
  have hx : 0 < x := pow_pos hb Q
  have hx₁ : x < 1 := pow_lt_one₀ hb.le hb₁ (by omega)
  have hP : 1/2 < twoLevelPurity x := by
    unfold twoLevelPurity
    apply (div_lt_div_iff₀ (by norm_num) (by positivity)).2
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hx₁.ne)]
  have hP₁ : twoLevelPurity x < 1 := by
    unfold twoLevelPurity
    apply (div_lt_one (by positivity)).2
    nlinarith only [hx]
  have hP₀ : 0 < twoLevelPurity x := lt_trans (by norm_num : (0:ℝ) < 1/2) hP
  have hPur := (partition_purity_iff_integrated_mean_defect L Q β hP₀).mpr hDefect
  refine normalized_contraction_of_partition_purity (spatialTorus3D L) hβ E
    (spatialTorus3D_p0_injective L) hQ hP hP₁ hb.le hPur ?_ v hv
  exact (purityExcitedCap_twoLevelPurity hx hx₁).le

open MathIR.YM.SU2WilsonPeriodDefectSecants
  (periodicMeanDefect_continuous periodicMeanDefect_antitone)

/-- Composite trapezoid value on equally spaced coupling panels from zero to β. -/
noncomputable def couplingTrapezoid (β : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (β / (n : ℝ)) / 2 *
    ∑ i ∈ Finset.range n, (f (β * i / n) + f (β * (i+1 : ℕ) / n))

private theorem abs_integral_sub_couplingTrapezoid_of_antitone
    {f : ℝ → ℝ} (hc : Continuous f) (hf : Antitone f)
    {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    |(∫ t in (0 : ℝ)..β, f t) - couplingTrapezoid β n f| ≤
      (β / (n : ℝ)) / 2 * (f 0 - f β) := by
  let t : ℕ → ℝ := fun i => β * i / n
  let step := β / (n : ℝ)
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hstep : 0 ≤ step := div_nonneg hβ (Nat.cast_nonneg n)
  have ht₀ : t 0 = 0 := by simp [t]
  have htₙ : t n = β := by simp [t, hn₀]
  have ht (i : ℕ) : t (i+1)-t i = step := by
    simp only [t, step, Nat.cast_add, Nat.cast_one]
    ring
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := t) (n := n)
    (f := f) (μ := volume) (fun i _ => hc.intervalIntegrable (t i) (t (i+1)))
  rw [ht₀, htₙ] at hsplit
  have hpanel (i : ℕ) :
      step * f (t (i+1)) ≤ (∫ x in t i..t (i+1), f x) ∧
      (∫ x in t i..t (i+1), f x) ≤ step * f (t i) := by
    have hi : t i ≤ t (i+1) := sub_nonneg.mp ((ht i).symm ▸ hstep)
    have hlow := intervalIntegral.integral_mono_on (μ := volume) hi (intervalIntegrable_const (c := f (t (i+1))))
      (hc.intervalIntegrable _ _) (fun x hx => hf hx.2)
    have hupp := intervalIntegral.integral_mono_on (μ := volume) hi (hc.intervalIntegrable _ _)
      (intervalIntegrable_const (c := f (t i))) (fun x hx => hf hx.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, ht] using And.intro hlow hupp
  have hlow := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (hpanel i).1)
  have hupp := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (hpanel i).2)
  rw [← Finset.mul_sum, hsplit] at hlow
  rw [← Finset.mul_sum, hsplit] at hupp
  have htelescope := Finset.sum_range_sub' (fun i => f (t i)) n
  rw [Finset.sum_sub_distrib, ht₀, htₙ] at htelescope
  have hwidth := congrArg (fun x : ℝ => step * x) htelescope
  change |(∫ x in (0 : ℝ)..β, f x) -
    step/2 * ∑ i ∈ Finset.range n, (f (t i) + f (t (i+1)))| ≤ step/2 * (f 0-f β)
  rw [Finset.sum_add_distrib]
  exact abs_le.mpr ⟨by nlinarith only [hlow, hwidth], by nlinarith only [hupp, hwidth]⟩

/-- Deterministic quadrature error on the signed integrand. The bound
uses each geometry's own total endpoint drop and requires no monotonicity
assumption on their difference. -/
theorem abs_integrated_mean_defect_sub_trapezoid
    (L Q : ℕ) [NeZero L] [NeZero Q] [NeZero (2*Q)]
    {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) :
    let f := periodicMeanDefect L (2*Q)
    let g := periodicMeanDefect L Q
    |(∫ t in (0 : ℝ)..β, f t - g t) -
      (couplingTrapezoid β n f - couplingTrapezoid β n g)| ≤
      (β / (n : ℝ)) / 2 * ((f 0-f β)+(g 0-g β)) := by
  intro f g
  have hf := periodicMeanDefect_continuous L (2*Q)
  have hg := periodicMeanDefect_continuous L Q
  have hT₁ := abs_integral_sub_couplingTrapezoid_of_antitone hf
    (periodicMeanDefect_antitone L (2*Q)) hβ hn
  have hT₂ := abs_integral_sub_couplingTrapezoid_of_antitone hg
    (periodicMeanDefect_antitone L Q) hβ hn
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  rw [show ((∫ t in (0:ℝ)..β, f t) - ∫ t in (0:ℝ)..β, g t) -
      (couplingTrapezoid β n f - couplingTrapezoid β n g) =
      ((∫ t in (0:ℝ)..β, f t) - couplingTrapezoid β n f) -
      ((∫ t in (0:ℝ)..β, g t) - couplingTrapezoid β n g) by ring]
  exact (abs_sub _ _).trans ((add_le_add hT₁ hT₂).trans_eq (by ring))

/-- An upper certificate for the finite-grid contrast and an upper
certificate for the total defect drop serve as the measured inputs. -/
theorem normalized_contraction_of_mean_defect_trapezoid
    (L Q : ℕ) [NeZero L] [NeZero Q] [NeZero (2*Q)]
    {β : ℝ} (hβ : 0 ≤ β) (hQ : 2 ≤ Q)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    {n : ℕ} (hn : 0 < n) {b U D : ℝ} (hb : 0 < b) (hb₁ : b < 1)
    (hGrid : couplingTrapezoid β n (periodicMeanDefect L (2*Q)) -
      couplingTrapezoid β n (periodicMeanDefect L Q) ≤ U)
    (hDrop : (periodicMeanDefect L (2*Q) 0 - periodicMeanDefect L (2*Q) β) +
      (periodicMeanDefect L Q 0 - periodicMeanDefect L Q β) ≤ D)
    (hBudget : (12 * (Q : ℝ) * (L : ℝ)^3) * (U + (β / (n : ℝ)) / 2 * D)
      ≤ -Real.log (twoLevelPurity (b^Q)))
    (v : physSubspace (spatialTorus3D L)) (hv : ⟪psi0Phys (spatialTorus3D L) E, v⟫ = 0) :
    ‖physTransferOpL2 (spatialTorus3D L) β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hStep : 0 ≤ (β / (n : ℝ)) / 2 := by positivity
  have h := (abs_le.mp (abs_integrated_mean_defect_sub_trapezoid L Q hβ hn)).2
  have hError := mul_le_mul_of_nonneg_left hDrop hStep
  refine normalized_contraction_of_integrated_mean_defect L Q hβ hQ E hb hb₁ ?_ v hv
  exact (mul_le_mul_of_nonneg_left (by linarith only [h, hGrid, hError]) (by positivity)).trans
    hBudget

#print axioms abs_integrated_mean_defect_sub_trapezoid
open FiniteWilsonSearch (positiveWeightAcceptance partition_le_acceptance_product)

/-- Same-space acceptance tests bound the inverse purity of a matched
Wilson box. The endpoints must identify the full and split partitions
on the shared probability space in that order. -/
theorem normalized_contraction_of_acceptance_ladder
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℕ → Ω → ℝ)
    (hW : ∀ j, Continuous (W j)) (hpos : ∀ j x, 0 < W j x)
    (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j < n, 0 < c j)
    (hTest : ∀ j < n, positiveWeightAcceptance μ (W j) (W (j+1)) (c j))
    (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (hp0 : Function.Injective S.p0) (Q : ℕ) [NeZero Q] [NeZero (2*Q)] (hQ : 2 ≤ Q)
    (hFull : (∫ x, W 0 x ∂μ) = full4DPeriodicWilsonPartition S β (2*Q))
    (hSplit : (∫ x, W n x ∂μ) = (full4DPeriodicWilsonPartition S β Q)^2)
    {P b : ℝ} (hP : 1/2 < P) (hP₁ : P < 1) (hb : 0 ≤ b)
    (hTolerance : P * (∏ j ∈ Finset.range n, c j) ≤ 1)
    (hThreshold : purityExcitedCap P ≤ b^Q)
    (v : physSubspace S) (hv : ⟪psi0Phys S E, v⟫ = 0) :
    ‖physTransferOpL2 S β v‖ / E.r0 ≤ b * ‖v‖ := by
  have hRatio := partition_le_acceptance_product μ W hW hpos n c hc hTest
  rw [hFull, hSplit] at hRatio
  have hQpos := full4DPeriodicWilsonPartition_pos S β Q
  have hFullPos := full4DPeriodicWilsonPartition_pos S β (2*Q)
  have hPpos : 0 ≤ P := by linarith only [hP]
  apply normalized_contraction_of_partition_purity S hβ E hp0 hQ hP hP₁ hb _ hThreshold v hv
  apply (le_div_iff₀ (pow_pos hQpos 2)).mpr
  calc
    _ ≤ P * ((∏ j ∈ Finset.range n, c j) * full4DPeriodicWilsonPartition S β (2*Q)) :=
      mul_le_mul_of_nonneg_left hRatio hPpos
    _ ≤ _ := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hTolerance hFullPos.le).trans_eq (one_mul _)

#print axioms normalized_contraction_of_acceptance_ladder

#print axioms normalized_contraction_of_mean_defect_trapezoid

#print axioms partition_purity_iff_integrated_mean_defect
#print axioms normalized_contraction_of_integrated_mean_defect

#print axioms normalized_contraction_of_partition_purity
#print axioms wilson_raw_preparation_and_partition_purity_to_temporal_decay

#print axioms periodicSecondDifference_hankel_nonneg

#print axioms wilson_raw_stencil_windows_to_temporal_continuum_decay

#print axioms wilsonDifferenceState_centered
#print axioms abs_periodic_second_difference_sub_corr_le_of_purity
#print axioms wilson_positive_lag_windows_to_temporal_continuum_decay
#print axioms wilson_periodic_windows_to_temporal_continuum_decay
#print axioms wilson_window_readout_to_continuum_decay_of_frequently_contraction
#print axioms wilson_prepared_to_continuum_decay_of_contraction
#print axioms wilson_window_readout_to_continuum_decay_of_frequently_joint
#print axioms wilson_shifted_first_effective_mass_of_window
#print axioms groundNormalizedWilson_corr_pow_shift
#print axioms wilson_prepared_readout_to_continuum_decay_of_first_effective_mass
#print axioms wilson_retained_ratio_of_effective_mass_bound
#print axioms wilson_retained_ratio_of_first_ratio
#print axioms wilson_retained_ratio_of_one_step_loss
#print axioms groundNormalizedWilson_pow_norm_sq_eq_corr
#print axioms wilson_prepared_readout_to_continuum_decay_of_frequently_joint
#print axioms wilson_prepared_readout_to_continuum_decay
#print axioms normalizedWilsonPreparedState_bounds
#print axioms wilson_energy_bound_of_physical_time_smoothing
#print axioms wilson_temporal_smoothing_transfer_difference_le
#print axioms wilson_dense_cofinal_readout_to_continuum_decay

end MathIR.YM.SU2WilsonCofinalContinuum
