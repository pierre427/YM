/-
  MathIR/YM/SU2PhysicalStrongCouplingGapBridge.lean
  -------------------------------------------------
  Volume-uniform strong-coupling gap on the physical eigen-data (DF route, H1 at strong coupling;
  radio scope seq 3626).  (`leanprover/lean4:v4.32.0`, Mathlib.)

  Inputs (all on main):
  * `BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third`: on `spatialTorus3D N`,
    `N ≥ 3`, `0 < β`, `7β < √3`, every bounded measurable gauge-invariant `φ` with `⟨φ, ψ₀⟩ = 0`
    satisfies `‖T_norm φ‖₂ ≤ ρ ‖φ‖₂`, `ρ := (7/√3) β`, with `ρ` independent of `N`.
  * `SU2PhysicalTransferEigenbasis`: the eigen-data `physEigenval`, `physPosIdx`,
    `physExcitationEnergy` of the compressed operator `physTransferOpL2` on `physSubspace`.

  Results (all KERNEL-CHECKED):
  * `physTransferOpL2_strongCoupling_gap_orth`: for `x ∈ physSubspace` with `x ⊥ psi0Phys`,
    `‖physTransferOpL2 x‖ ≤ ρ · r0 · ‖x‖`.  Proof: density of continuous functions in `L²`,
    pushed through `gaugeProjL2` (so the approximants are gauge-invariant) and the projection
    off `ψ₀`.
  * `physEigenval_excited_le_strongCoupling`: `λ_n ≤ ρ · r0` for every `n ≥ 1`.
  * `physExcitationEnergy_ge_strongCoupling`: every excited `k ≠ physZeroIdx` has
    `−log ρ ≤ E_k`, with `0 < −log ρ`.  The rate `M_sc := −log ρ` does not depend on `N`:
    this is H1 in LATTICE units at fixed strong coupling, `N`-uniform in place of the
    finite-volume Doeblin rate `−log(1 − e^{−4β(|P|+|E|)}) ≈ e^{−24βN³}`.
  * `physExcZ_le_strongCoupling_pow`: `excZ(R) ≤ ρ^{R−2} · excZ(2)` for `R ≥ 2`.
  * `physStrongCoupling_df_firstDiff_le_bounded`: the DF bound
    (`BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded`) with the `N`-uniform rate
    `M_sc` on the physical eigen-data, marked inputs `w`, `K`, `h0/h1/h2` explicit.

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Anything in PHYSICAL units or at weak coupling: `M_sc` is a lattice-unit rate on the window
    `0 < β < √3/7`; `M_sc · a → 0` and the continuum limit are not addressed.
  - `Z_R → 1` on the isotropic box.  The only available bound is
    `excZ(2) = Z_2/r0² − 1 ≤ e^{24βN³} − 1` (fixed-slice pressure module; no lower bound is
    proved), so this estimate alone does not give `Z_R → 1` along `R ≍ N`; a cluster bound on
    the excited trace is still required (periodic KP / Ursell line).
  - The marked identification `w` (marked H0) and the actual marked Wilson Gram: inputs here.
-/
import MathIR.YM.SU2PhysicalTransferEigenbasisBridge
import MathIR.YM.BridgeForwardLipschitzThird

set_option autoImplicit false

open scoped BigOperators NNReal ENNReal RealInnerProductSpace
open MeasureTheory Filter Topology TopologicalSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2PhysicalTransferEigenbasis

namespace MathIR.YM.SU2PhysicalStrongCouplingGap

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "S" => spatialTorus3D N

/-- The strong-coupling contraction rate `ρ = (7/√3) β`. -/
def scRate (β : ℝ) : ℝ := (7 / Real.sqrt 3) * β

lemma scRate_pos {β : ℝ} (hβ : 0 < β) : 0 < scRate β := by
  unfold scRate; have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num); positivity

lemma scRate_lt_one {β : ℝ} (h7 : 7 * β < Real.sqrt 3) : scRate β < 1 := by
  unfold scRate
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_mul_eq_mul_div, div_lt_one hs]; exact h7

/-- Non-vacuity: at `β = 6/25` (inside `7β < √3`) the rate is a genuine positive gap. -/
theorem scGap_nonvacuous : 0 < (6 / 25 : ℝ) ∧ 7 * (6 / 25 : ℝ) < Real.sqrt 3 ∧
    0 < -Real.log (scRate (6 / 25)) := by
  have h7 := MathIR.YM.BridgeForwardLipschitzThird.six_twentyfifths_in_third_window
  have h7' : 7 * (6 / 25 : ℝ) < Real.sqrt 3 := h7.2.1
  refine ⟨by norm_num, h7', ?_⟩
  have hρ0 := scRate_pos (β := 6 / 25) (by norm_num)
  have hρ1 := scRate_lt_one h7'
  linarith [Real.log_neg hρ0 hρ1]

/-- **Lifted volume-uniform strong-coupling gap on `psi0Phys ⊥` in `physSubspace`.** -/
theorem physTransferOpL2_strongCoupling_gap_orth (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair S β)
    (x : physSubspace S) (hx : ⟪psi0Phys S E, x⟫ = 0) :
    ‖physTransferOpL2 S β x‖ ≤ scRate β * E.r0 * ‖x‖ := by
  set ρ : ℝ := scRate β with hρdef
  have huniq := canonicalPrincipalEigenpair_unique S β E
  have hψeq : (canonicalPrincipalEigenpair S β).ψ0 = E.ψ0 := huniq.2.symm
  have hTeq : transferOpNorm (canonicalPrincipalEigenpair S β) = transferOpNorm E := by
    unfold transferOpNorm; rw [huniq.1]
  have hψ0_gi : IsGaugeInvariantObs S E.ψ0 := by
    rw [← hψeq]; exact canonicalPrincipalEigenpair_gaugeInvariant S β
  haveI : CompactSpace (SpatialConfig S) := inferInstance
  haveI : (sliceHaar S).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar S) (𝕜 := ℝ) (by norm_num)
  set Porth : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) :=
    ContinuousLinearMap.id ℝ _ -
      (InnerProductSpace.toDual ℝ _ (obsToL2 S E.ψ0)).smulRight (obsToL2 S E.ψ0)
  set Φ : Lp ℝ 2 (sliceHaar S) →L[ℝ] Lp ℝ 2 (sliceHaar S) := Porth.comp (gaugeProjL2 S)
  have hclosed : IsClosed {y : Lp ℝ 2 (sliceHaar S) |
      ‖transferOpL2 S β (Φ y)‖ ≤ ρ * E.r0 * ‖Φ y‖} :=
    isClosed_le (continuous_norm.comp ((transferOpL2 S β).comp Φ).continuous)
      (continuous_const.mul (continuous_norm.comp Φ.continuous))
  have hnorm_obs : ∀ h : BoundedMeasurableObs (SpatialConfig S),
      ‖obsToL2 S h‖ = l2Norm (sliceHaar S) h := fun h => by
    have hsq : ‖obsToL2 S h‖ ^ 2 = (l2Norm (sliceHaar S) h) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, obsToL2_inner, l2Norm_sq]
      simp only [l2Inner, l2NormSq, sq]
    nlinarith [norm_nonneg (obsToL2 S h), l2Norm_nonneg (sliceHaar S) h]
  have hsub : Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ) ⊆
      {y : Lp ℝ 2 (sliceHaar S) | ‖transferOpL2 S β (Φ y)‖ ≤ ρ * E.r0 * ‖Φ y‖} := by
    rintro _ ⟨f, rfl⟩
    change ‖transferOpL2 S β (Φ (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f))‖ ≤
      ρ * E.r0 * ‖Φ (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ f)‖
    rw [continuousMap_toLp_eq_obsToL2]
    set ho := gaugeProj S (contToObs S f)
    have hP : gaugeProjL2 S (obsToL2 S (contToObs S f)) = obsToL2 S ho :=
      gaugeProjL2_obsToL2 S _
    set c := l2Inner (sliceHaar S) E.ψ0 ho
    set g : BoundedMeasurableObs (SpatialConfig S) := ho - c • E.ψ0
    have hΦ_eq : Φ (obsToL2 S (contToObs S f)) = obsToL2 S g := by
      change Porth (gaugeProjL2 S (obsToL2 S (contToObs S f))) = obsToL2 S g
      rw [hP]
      apply Lp.ext
      have hc_eq : ⟪obsToL2 S E.ψ0, obsToL2 S ho⟫ = c := obsToL2_inner S E.ψ0 ho
      change ((obsToL2 S ho - ⟪obsToL2 S E.ψ0, obsToL2 S ho⟫ • obsToL2 S E.ψ0 :
        Lp ℝ 2 (sliceHaar S)) : SpatialConfig S → ℝ) =ᵐ[sliceHaar S]
          (obsToL2 S g : SpatialConfig S → ℝ)
      rw [hc_eq]
      filter_upwards [Lp.coeFn_sub (obsToL2 S ho) (c • obsToL2 S E.ψ0),
        Lp.coeFn_smul c (obsToL2 S E.ψ0), obsToL2_coeFn_ae S ho,
        obsToL2_coeFn_ae S E.ψ0, obsToL2_coeFn_ae S g] with U h1 h2 h3 h4 h5
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, h5]; rfl
    have hg_orth : l2Inner (sliceHaar S) E.ψ0 g = 0 := by
      dsimp only [g]
      have hself : l2Inner (sliceHaar S) E.ψ0 E.ψ0 = l2NormSq (sliceHaar S) E.ψ0 := by
        simp only [l2Inner, l2NormSq, sq]
      rw [l2Inner_sub_right, l2Inner_smul_right, hself, E.norm_sq_eq_one, mul_one, sub_self]
    have hg_gi : IsGaugeInvariantObs S g := by
      intro k U
      have h1 := gaugeProj_gauge_invariant S (contToObs S f) k U
      have h2 := hψ0_gi k U
      change ho (gaugeAct S k U) - c * E.ψ0 (gaugeAct S k U) = ho U - c * E.ψ0 U
      rw [h1, h2]
    have hg_orth' : l2Inner (sliceHaar S) g (canonicalPrincipalEigenpair S β).ψ0 = 0 := by
      rw [hψeq, l2Inner_comm]; exact hg_orth
    have h1 := MathIR.YM.BridgeForwardLipschitzThird.lipschitz_transfer_gap_physical_third hN hβ h7 g hg_gi hg_orth'
    rw [hTeq] at h1
    have hTnorm : l2Norm (sliceHaar S) (transferOpNorm E g) =
        E.r0⁻¹ * l2Norm (sliceHaar S) (transferOp S β g) := by
      unfold transferOpNorm
      change l2Norm (sliceHaar S) (E.r0⁻¹ • transferOp S β g) = _
      rw [l2Norm_smul, abs_of_pos (inv_pos.mpr E.r0_pos)]
    rw [hTnorm] at h1
    rw [hΦ_eq, transferOpL2_obsToL2, hnorm_obs, hnorm_obs]
    have hmul := mul_le_mul_of_nonneg_left h1 E.r0_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ E.r0_pos.ne', one_mul] at hmul
    have : E.r0 * (7 / Real.sqrt 3 * β * l2Norm (sliceHaar S) g) =
        ρ * E.r0 * l2Norm (sliceHaar S) g := by rw [hρdef]; unfold scRate; ring
    linarith
  have hmem : x.1 ∈ closure (Set.range (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar S) ℝ)) := by
    rw [hdense.closure_eq]; exact Set.mem_univ x.1
  have hres : ‖transferOpL2 S β (Φ x.1)‖ ≤ ρ * E.r0 * ‖Φ x.1‖ :=
    hclosed.closure_subset_iff.mpr hsub hmem
  have hΦx : Φ x.1 = x.1 := by
    change Porth (gaugeProjL2 S x.1) = x.1
    rw [(mem_physSubspace_iff S x.1).mp x.2]
    change x.1 - ⟪obsToL2 S E.ψ0, x.1⟫ • obsToL2 S E.ψ0 = x.1
    have h0 : ⟪obsToL2 S E.ψ0, x.1⟫ = 0 := hx
    rw [h0, zero_smul, sub_zero]
  change ‖transferOpL2 S β x.1‖ ≤ ρ * E.r0 * ‖x.1‖
  rwa [hΦx] at hres

/-- **Every excited physical eigenvalue lies below `ρ · r0`, uniformly in `N`.** -/
theorem physEigenval_excited_le_strongCoupling (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair S β) (n : ℕ) (hn : 1 ≤ n) :
    physEigenval S hβ.le n ≤ scRate β * E.r0 := by
  have hβ0 : 0 ≤ β := hβ.le
  have hspec := physTransferOpL2_spectral S hβ0
  have h0_eq : physEigenval S hβ0 0 = E.r0 := (physEigenval_zero_eq_r0 S hβ0 E).1
  have h0_pos : 0 < physEigenval S hβ0 0 := by rw [h0_eq]; exact E.r0_pos
  by_cases hn_pos : 0 < physEigenval S hβ0 n
  · have he0_eig : physTransferOpL2 S β (physEigenvec S hβ0 0) = E.r0 • physEigenvec S hβ0 0 := by
      rw [hspec.2.2.2.1 0, h0_eq]
    have he0_eq := physTransferOpL2_r0_eigenspace_simple S hβ0 E (physEigenvec S hβ0 0) he0_eig
    have he0_norm : ‖physEigenvec S hβ0 0‖ = 1 := hspec.2.2.2.2.1.1 ⟨0, h0_pos⟩
    have hc_ne : ⟪psi0Phys S E, physEigenvec S hβ0 0⟫ ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at he0_eq
      rw [he0_eq, norm_zero] at he0_norm
      norm_num at he0_norm
    have horth0 : ⟪physEigenvec S hβ0 0, physEigenvec S hβ0 n⟫ = 0 :=
      hspec.2.2.2.2.1.2 (i := ⟨0, h0_pos⟩) (j := ⟨n, hn_pos⟩)
        (by intro h; have h1 : (0 : ℕ) = n := congrArg Subtype.val h; omega)
    have horth_psi0 : ⟪psi0Phys S E, physEigenvec S hβ0 n⟫ = 0 := by
      rw [he0_eq, Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
        ← Submodule.coe_inner] at horth0
      exact (mul_eq_zero.mp horth0).resolve_left hc_ne
    have hgap := physTransferOpL2_strongCoupling_gap_orth hN hβ h7 E (physEigenvec S hβ0 n)
      horth_psi0
    rw [hspec.2.2.2.1 n, norm_smul, Real.norm_eq_abs, abs_of_pos hn_pos,
      hspec.2.2.2.2.1.1 ⟨n, hn_pos⟩, mul_one, mul_one] at hgap
    exact hgap
  · have hlam0 : physEigenval S hβ0 n = 0 := le_antisymm (not_lt.mp hn_pos) (hspec.1 n)
    rw [hlam0]
    exact mul_nonneg (scRate_pos hβ).le E.r0_pos.le

/-- **`N`-uniform excitation gap `M_sc = −log ρ` (lattice units, strong coupling).** -/
theorem physExcitationEnergy_ge_strongCoupling (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair S β) :
    0 < -Real.log (scRate β) ∧
    ∀ k : physPosIdx S hβ.le, k ≠ physZeroIdx S hβ.le E →
      -Real.log (scRate β) ≤ physExcitationEnergy S hβ.le E k := by
  refine ⟨by linarith [Real.log_neg (scRate_pos hβ) (scRate_lt_one h7)], fun k hk => ?_⟩
  have hk0 : k.1 ≠ 0 := fun h => hk (Subtype.ext h)
  have hle := physEigenval_excited_le_strongCoupling hN hβ h7 E k.1 (Nat.pos_of_ne_zero hk0)
  have hdiv_le : physEigenval S hβ.le k.1 / E.r0 ≤ scRate β := (div_le_iff₀ E.r0_pos).mpr hle
  have hdiv_pos : 0 < physEigenval S hβ.le k.1 / E.r0 := div_pos k.2 E.r0_pos
  unfold physExcitationEnergy
  linarith [Real.log_le_log hdiv_pos hdiv_le]

/-- **Excited trace contracts at the `N`-uniform rate:** `excZ(R) ≤ ρ^{R−2} · excZ(2)`. -/
theorem physExcZ_le_strongCoupling_pow (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair S β) (R : ℕ) (hR : 2 ≤ R) :
    BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ.le E) (R : ℝ)
        (physZeroIdx S hβ.le E) ≤
      scRate β ^ (R - 2) *
        BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ.le E) (2 : ℝ)
          (physZeroIdx S hβ.le E) := by
  classical
  set Ek := physExcitationEnergy S hβ.le E
  set i₀ := physZeroIdx S hβ.le E
  obtain ⟨-, hgap⟩ := physExcitationEnergy_ge_strongCoupling hN hβ h7 E
  have hρ0 : 0 < scRate β := scRate_pos hβ
  have hZ2 := (physZth_eq_normalized_seamGauge S hβ.le E 2 le_rfl).1
  have hZ2' : Summable (fun k => Real.exp (-((2 : ℝ) * Ek k))) := by
    simpa using hZ2
  have hpt : ∀ k, (if k = i₀ then (0 : ℝ) else Real.exp (-((R : ℝ) * Ek k))) ≤
      scRate β ^ (R - 2) * (if k = i₀ then 0 else Real.exp (-((2 : ℝ) * Ek k))) := by
    intro k
    by_cases hk : k = i₀
    · simp [hk]
    · rw [if_neg hk, if_neg hk]
      have hE : -Real.log (scRate β) ≤ Ek k := hgap k hk
      have hexp : Real.exp (-Ek k) ≤ scRate β := by
        calc Real.exp (-Ek k) ≤ Real.exp (Real.log (scRate β)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = scRate β := Real.exp_log hρ0
      have hpow : Real.exp (-Ek k) ^ (R - 2) ≤ scRate β ^ (R - 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hexp _
      have hsplit : Real.exp (-((R : ℝ) * Ek k)) =
          Real.exp (-Ek k) ^ (R - 2) * Real.exp (-((2 : ℝ) * Ek k)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        have : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by
          rw [Nat.cast_sub hR]; norm_num
        rw [this]; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have hnn : ∀ k, 0 ≤ (if k = i₀ then (0 : ℝ) else Real.exp (-((R : ℝ) * Ek k))) := by
    intro k; split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hs2 : Summable (fun k => if k = i₀ then (0 : ℝ) else Real.exp (-((2 : ℝ) * Ek k))) := by
    refine hZ2'.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
  have hsR : Summable (fun k => scRate β ^ (R - 2) *
      (if k = i₀ then (0 : ℝ) else Real.exp (-((2 : ℝ) * Ek k)))) := hs2.mul_left _
  unfold BridgeTwoMarkedThermalToVacuum.excZ
  rw [← tsum_mul_left]
  exact (hsR.of_nonneg_of_le hnn hpt).tsum_le_tsum hpt hsR

/-- **DF bound at the `N`-uniform strong-coupling rate `M_sc = −log ρ`** (eigen-data level;
marked inputs explicit). -/
theorem physStrongCoupling_df_firstDiff_le_bounded (hN : 3 ≤ N) {β : ℝ} (hβ : 0 < β)
    (h7 : 7 * β < Real.sqrt 3) (E : PrincipalEigenpair S β)
    (w : physPosIdx S hβ.le → physPosIdx S hβ.le → ℝ) (hw : ∀ j i, 0 ≤ w j i)
    {K : ℝ} (hK : ∀ i, BridgeTwoMarkedThermalToVacuum.col w i ≤ K)
    {R Θ : ℕ} [NeZero R] [NeZero Θ] (hR : 2 ≤ R) (hΘ : 2 ≤ Θ)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (h0 : Summable (BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ.le E) w (R : ℝ)))
    (h1 : Summable fun p =>
      BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ.le E) w (R : ℝ) p *
        Real.exp (-(t * BridgeTwoPeriodicFirstDifference.omega (physExcitationEnergy S hβ.le E) p)))
    (h2 : Summable fun p =>
      BridgeTwoPeriodicFirstDifference.coef (physExcitationEnergy S hβ.le E) w (R : ℝ) p *
        Real.exp (-((t + s) *
          BridgeTwoPeriodicFirstDifference.omega (physExcitationEnergy S hβ.le E) p))) :
    BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ.le E) w (R : ℝ) t (Θ : ℝ) -
      BridgeTwoMarkedThermalToVacuum.perGram (physExcitationEnergy S hβ.le E) w (R : ℝ) (t + s)
        (Θ : ℝ) ≤
      K * (Real.exp (-(t * -Real.log (scRate β))) *
            BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ.le E) (R : ℝ) +
          (1 - Real.exp (-(s * -Real.log (scRate β)))) *
            BridgeTwoMarkedThermalToVacuum.excZ (physExcitationEnergy S hβ.le E) (R : ℝ)
              (physZeroIdx S hβ.le E)) /
        BridgeTwoMarkedThermalToVacuum.Zth (physExcitationEnergy S hβ.le E) (Θ : ℝ) := by
  classical
  obtain ⟨hgap0, hgap⟩ := physExcitationEnergy_ge_strongCoupling hN hβ h7 E
  have hZR := physZth_eq_normalized_seamGauge S hβ.le E R hR
  have hZΘ := physZth_eq_normalized_seamGauge S hβ.le E Θ hΘ
  exact BridgeTwoPeriodicFirstDifference.perGram_firstDiff_le_bounded
    (physExcitationEnergy S hβ.le E) w hw
    (physExcitationEnergy_nonneg S hβ.le E)
    (physExcitationEnergy_zero S hβ.le E)
    hgap0.le hgap hK ht hs (lt_of_lt_of_le zero_lt_one hZΘ.2.2) hZR.1 h0 h1 h2

end

end MathIR.YM.SU2PhysicalStrongCouplingGap

#print axioms MathIR.YM.SU2PhysicalStrongCouplingGap.scGap_nonvacuous
#print axioms MathIR.YM.SU2PhysicalStrongCouplingGap.physTransferOpL2_strongCoupling_gap_orth
#print axioms MathIR.YM.SU2PhysicalStrongCouplingGap.physEigenval_excited_le_strongCoupling
#print axioms MathIR.YM.SU2PhysicalStrongCouplingGap.physExcitationEnergy_ge_strongCoupling
#print axioms MathIR.YM.SU2PhysicalStrongCouplingGap.physExcZ_le_strongCoupling_pow
#print axioms MathIR.YM.SU2PhysicalStrongCouplingGap.physStrongCoupling_df_firstDiff_le_bounded
