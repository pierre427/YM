import MathIR.YM.SU2WilsonTwoSliceClusteringDirichlet
import MathIR.YM.GroundedMassGapTop
import MathIR.YM.ContinuumOSHamiltonianAndSpectralGapBridge

/-!
  MathIR/YM/SU2ContinuumCrosswordBridge.lean
  ------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Crossword Round 1 bridge snapping S4's volume-uniform variance floor & two-slice
  clustering theorems into `GroundedMassGapTop` and `ContinuumOSHamiltonianAndSpectralGapBridge`:

  1. **`HasTransferGap` → Dense Cofinal Correlator Decay (`hasTransferGap_to_dense_cofinal_corr`):**
     Bridges `GroundedMassGapTop.HasTransferGap L β m` (stated on `BoundedMeasurableObs` for
     `canonicalPrincipalEigenpair`) directly to the dense-subset decay premises `(hD1, hD2, hD3)`
     of `SU2WilsonTwoSliceClusteringDirichlet.wilson_blockAvgPlaq_expClustering_to_continuum_decay`,
     using the density of `obsToL2` in `Lp ℝ 2 (sliceHaar _)`.

  2. **End-to-End Continuum OS + Continuous-Time Semigroup & Hamiltonian Mass Gap
     (`groundedMassGap_expClustering_to_continuum_os_and_hamiltonian`):**
     Snaps `GroundedMassGapTop.PhysicalMassGap` + S4 Wave 4's
     `wilson_blockAvgPlaq_expClustering_to_continuum_decay` +
     `ContinuumOSHamiltonianAndSpectralGapBridge.continuum_semigroup_and_hamiltonian_mass_gap`
     along the exact two-loop asymptotic-scaling lattice spacing `a(β) = asymptoticSpacing β`.

  3. **100% Zero-Hypothesis Fixed-`β` Infinite-Volume Spectral-Measure OS Semigroup &
     Hamiltonian Form Mass Gap (`strongCoupling_unconditional_spectral_measure_hamiltonian_gap`):**
     For EVERY `0 < β < 1 / 7` (with ZERO external hypotheses!), combines:
     - `GroundedMassGapTop.ir_transferGap` (from `StrongCouplingTransferGapClosure`), and
     - S4 Wave 2's volume-uniform variance floor `smearedSinglePlaqVec_bare_norm_sq_ge_uniform`
       (`Var_{L,β}(P_p) ≥ projectedPivotRadius β ^ 2 / 2 > 0`, uniform in `L ≥ 2`),
     into `ContinuumOSHamiltonianAndSpectralGapBridge.continuum_subsequence_spectral_measure_mass_gap`,
     yielding an infinite-volume subsequence whose spectral measure `ν` satisfies:
     - `ν (Set.Ioo 0 (-Real.log (7 * β))) = 0`,
     - `0 < ν (Set.Ici (-Real.log (7 * β)))`,
     - `‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-(-Real.log (7 * β)) * t) * ‖f‖` for `f ⊥ Ω`,
     - `(-Real.log (7 * β)) * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f` for `f ⊥ Ω ∩ D_form(H)`.

  `what_it_does_not_establish`:
  - `groundedMassGap_expClustering_to_continuum_os_and_hamiltonian` is conditional on
    `GroundedMassGapTop.PhysicalMassGap`, weak-coupling off-diagonal two-slice clustering,
    and block susceptibility growth `β_k * χ_{B_k} ≥ C / (K * a_k)`.
  - `strongCoupling_unconditional_spectral_measure_hamiltonian_gap` is unconditional, but
    holds at fixed strong coupling `0 < β < 1 / 7` in lattice units (`a = 1`, `L → ∞`),
    not in the weak-coupling continuum limit `β → ∞`.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace ENNReal
open Filter Topology MeasureTheory ProbabilityTheory Set
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
  (canonicalPrincipalEigenpair canonicalPrincipalEigenpair_gaugeInvariant)
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth corr corr_zero)
open MathIR.YM.SU2WilsonCofinalContinuum
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonProjectedPivotVariance
open MathIR.YM.SU2WilsonPlaquetteVarianceFloor
open MathIR.YM.SU2WilsonBlockAvgDirichlet
open MathIR.YM.SU2WilsonTwoSliceClusteringDirichlet
open MathIR.YM.GroundedMassGapTop
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.ContinuumOSHamiltonianAndSpectralGap

namespace MathIR.YM.SU2ContinuumCrosswordBridge

/-! ## 1. `HasTransferGap` → dense cofinal correlator decay -/

/-- Density of `obsToL2` in `Lp ℝ 2 (sliceHaar (spatialTorus3D L))`. -/
private theorem denseObsToL2 (L : ℕ) [NeZero L] :
    DenseRange (obsToL2 (spatialTorus3D L)) := by
  haveI : (sliceHaar (spatialTorus3D L)).WeaklyRegular := Measure.Regular.weaklyRegular
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) (sliceHaar (spatialTorus3D L)) ℝ) :=
    ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) (μ := sliceHaar (spatialTorus3D L))
      (𝕜 := ℝ) (by norm_num)
  refine hdense.mono ?_
  rintro y ⟨f, rfl⟩
  exact ⟨contToObs (spatialTorus3D L) f,
    (continuousMap_toLp_eq_obsToL2 (spatialTorus3D L) f).symm⟩

/-- Dense gauge-invariant bounded-observable orthogonal subspace inside `physSubspace (spatialTorus3D L)`. -/
def denseGaugeInvOrthSet (L : ℕ) [NeZero L] (β : ℝ) :
    Set (physSubspace (spatialTorus3D L)) :=
  {x : physSubspace (spatialTorus3D L) |
    ∃ φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)),
      IsGaugeInvariantObs (spatialTorus3D L) φ ∧
      l2Inner (sliceHaar (spatialTorus3D L)) φ
        (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = 0 ∧
      x.1 = obsToL2 (spatialTorus3D L) φ}

/-- Every element of `denseGaugeInvOrthSet L β` is orthogonal to `psi0Phys`. -/
theorem denseGaugeInvOrthSet_orth (L : ℕ) [NeZero L] (β : ℝ)
    {x : physSubspace (spatialTorus3D L)} (hx : x ∈ denseGaugeInvOrthSet L β) :
    ⟪psi0Phys (spatialTorus3D L) (canonicalPrincipalEigenpair (spatialTorus3D L) β), x⟫ = 0 := by
  rcases hx with ⟨φ, _, hφ0, hx1⟩
  change ⟪obsToL2 (spatialTorus3D L) (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0, x.1⟫ = 0
  rw [hx1, obsToL2_inner, l2Inner_comm]
  exact hφ0

/-- `denseGaugeInvOrthSet L β` is dense in the vacuum-orthogonal complement of `physSubspace`. -/
theorem denseGaugeInvOrthSet_dense (L : ℕ) [NeZero L] (β : ℝ)
    {x : physSubspace (spatialTorus3D L)}
    (hx : ⟪psi0Phys (spatialTorus3D L) (canonicalPrincipalEigenpair (spatialTorus3D L) β), x⟫ = 0) :
    x ∈ closure (denseGaugeInvOrthSet L β) := by
  let S := spatialTorus3D L
  let E := canonicalPrincipalEigenpair S β
  let ψ0 : Lp ℝ 2 (sliceHaar S) := obsToL2 S E.ψ0
  -- Projection `P(y) = gaugeProjL2 S y - ⟪ψ0, gaugeProjL2 S y⟫ • ψ0` onto `physSubspace ∩ ψ0ᗮ`
  let P : Lp ℝ 2 (sliceHaar S) → Lp ℝ 2 (sliceHaar S) :=
    fun y => gaugeProjL2 S y - ⟪ψ0, gaugeProjL2 S y⟫ • ψ0
  have hP_cont : Continuous P := by
    have h1 : Continuous (fun y : Lp ℝ 2 (sliceHaar S) => ⟪ψ0, gaugeProjL2 S y⟫) :=
      continuous_const.inner (gaugeProjL2 S).continuous
    exact (gaugeProjL2 S).continuous.sub (h1.smul continuous_const)
  have hPx : P x.1 = x.1 := by
    have hgx : gaugeProjL2 S x.1 = x.1 := (mem_physSubspace_iff S x.1).mp x.2
    have h0 : ⟪ψ0, x.1⟫ = 0 := hx
    simp only [P, hgx, h0, zero_smul, sub_zero]
  -- By `denseObsToL2`, approximate `x.1` in `Lp` by `obsToL2 S g`
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hnhds : {y : Lp ℝ 2 (sliceHaar S) | dist (P y) (P x.1) < ε} ∈ 𝓝 x.1 :=
    (hP_cont.continuousAt.eventually (Metric.ball_mem_nhds (P x.1) hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨g, hz_ball⟩ :=
    (denseObsToL2 L).exists_mem_open Metric.isOpen_ball ⟨x.1, Metric.mem_ball_self hδ⟩
  -- Actually `z = obsToL2 S g` is in `Metric.ball x.1 δ`!
  -- Let's construct the bounded gauge-invariant orthogonal observable `φ` from `g`:
  let gp := gaugeProj S g
  let c := l2Inner (sliceHaar S) gp E.ψ0
  let φ : BoundedMeasurableObs (SpatialConfig S) := gp - c • E.ψ0
  have hφ_inv : IsGaugeInvariantObs S φ := by
    intro u U
    change gp (gaugeAct S u U) - c * E.ψ0 (gaugeAct S u U) = gp U - c * E.ψ0 U
    rw [gaugeProj_gauge_invariant S g u U, canonicalPrincipalEigenpair_gaugeInvariant S β u U]
  have hφ_orth : l2Inner (sliceHaar S) φ E.ψ0 = 0 := by
    unfold φ
    rw [l2Inner_sub_left, l2Inner_smul_left]
    have hnorm : l2Inner (sliceHaar S) E.ψ0 E.ψ0 = 1 := by
      have h := E.norm_sq_eq_one
      unfold l2NormSq at h
      simpa only [l2Inner, sq] using h
    rw [hnorm, mul_one, sub_self]
  have hφ_l2 : obsToL2 S φ = P (obsToL2 S g) := by
    have h1 : gaugeProjL2 S (obsToL2 S g) = obsToL2 S gp := gaugeProjL2_obsToL2 S g
    have h2 : ⟪ψ0, obsToL2 S gp⟫ = c := by
      rw [obsToL2_inner, l2Inner_comm]
    simp only [P, h1, h2]
    apply Lp.ext
    filter_upwards [obsToL2_coeFn_ae S φ, obsToL2_coeFn_ae S gp, obsToL2_coeFn_ae S E.ψ0,
      Lp.coeFn_sub (obsToL2 S gp) (c • obsToL2 S E.ψ0),
      Lp.coeFn_smul c (obsToL2 S E.ψ0)] with U ha hb hc hd he
    rw [ha, hd, Pi.sub_apply, hb, he, Pi.smul_apply, hc]
    rfl
  have hφ_mem : obsToL2 S φ ∈ physSubspace S := by
    rw [mem_physSubspace_iff, gaugeProjL2_obsToL2, gaugeProj_eq_self_of_invariant S φ hφ_inv]
  refine ⟨⟨obsToL2 S φ, hφ_mem⟩, ⟨φ, hφ_inv, hφ_orth, rfl⟩, ?_⟩
  change dist x.1 (obsToL2 S φ) < ε
  rw [dist_comm, hφ_l2, ← hPx]
  exact hball hz_ball

/-- Iterating `transferOpNorm E` preserves gauge invariance and vacuum orthogonality, and
contracts `l2Norm` by `exp (-m)` at every step under `HasTransferGap L β m`. -/
private theorem transferOpNorm_iter_bound {L : ℕ} [NeZero L] {β m : ℝ}
    (hGap : HasTransferGap L β m)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hφ_inv : IsGaugeInvariantObs (spatialTorus3D L) φ)
    (hφ_orth : l2Inner (sliceHaar (spatialTorus3D L)) φ
      (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = 0) :
    ∀ n : ℕ,
      IsGaugeInvariantObs (spatialTorus3D L)
        ((transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D L) β))^[n] φ) ∧
      l2Inner (sliceHaar (spatialTorus3D L))
        ((transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D L) β))^[n] φ)
        (canonicalPrincipalEigenpair (spatialTorus3D L) β).ψ0 = 0 ∧
      l2Norm (sliceHaar (spatialTorus3D L))
        ((transferOpNorm (canonicalPrincipalEigenpair (spatialTorus3D L) β))^[n] φ) ≤
        Real.exp (-m) ^ n * l2Norm (sliceHaar (spatialTorus3D L)) φ := by
  let S := spatialTorus3D L
  let E := canonicalPrincipalEigenpair S β
  intro n
  induction n with
  | zero =>
    simp [hφ_inv, hφ_orth]
  | succ k ih =>
    rcases ih with ⟨hinv_k, horth_k, hnorm_k⟩
    rw [Function.iterate_succ_apply']
    have hinv_next : IsGaugeInvariantObs S (transferOpNorm E ((transferOpNorm E)^[k] φ)) := by
      intro g U
      exact congrArg (E.r0⁻¹ * ·)
        (transferOp_preserves_gaugeInvariant S β ((transferOpNorm E)^[k] φ) hinv_k g U)
    have horth_next : l2Inner (sliceHaar S) (transferOpNorm E ((transferOpNorm E)^[k] φ)) E.ψ0 = 0 := by
      have hfix : transferOpNorm E E.ψ0 = E.ψ0 := by
        change E.r0⁻¹ • transferOp S β E.ψ0 = E.ψ0
        rw [E.eigen, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]
      rw [← transferOpNorm_selfAdjoint, hfix]
      exact horth_k
    have hstep := hGap _ hinv_k horth_k
    refine ⟨hinv_next, horth_next, ?_⟩
    calc l2Norm (sliceHaar S) (transferOpNorm E ((transferOpNorm E)^[k] φ))
        ≤ Real.exp (-m) * l2Norm (sliceHaar S) ((transferOpNorm E)^[k] φ) := hstep
      _ ≤ Real.exp (-m) * (Real.exp (-m) ^ k * l2Norm (sliceHaar S) φ) :=
          mul_le_mul_of_nonneg_left hnorm_k (Real.exp_pos _).le
      _ = Real.exp (-m) ^ (k + 1) * l2Norm (sliceHaar S) φ := by rw [pow_succ']; ring

/-- Exact identification of `((physTransferOpL2 S β)^n x)` with `E.r0 ^ n • obsToL2 ((transferOpNorm E)^[n] φ)`. -/
private theorem physTransferOpL2_pow_obsToL2 {L : ℕ} [NeZero L] {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (φ : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (x : physSubspace (spatialTorus3D L)) (hx : x.1 = obsToL2 (spatialTorus3D L) φ) :
    ∀ n : ℕ,
      (E.r0⁻¹ ^ n) • (((physTransferOpL2 (spatialTorus3D L) β ^ n) x :
          physSubspace (spatialTorus3D L)) : Lp ℝ 2 (sliceHaar (spatialTorus3D L))) =
        obsToL2 (spatialTorus3D L) ((transferOpNorm E)^[n] φ) := by
  let S := spatialTorus3D L
  intro n
  induction n with
  | zero =>
    simp [hx]
  | succ k ih =>
    rw [physTransferOpL2_pow_coe, pow_succ', pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, Function.iterate_succ_apply', mul_smul,
      ← ContinuousLinearMap.map_smul, ← physTransferOpL2_pow_coe, ih,
      transferOpL2_obsToL2]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul E.r0⁻¹ (obsToL2 S (transferOp S β ((transferOpNorm E)^[k] φ))),
      obsToL2_coeFn_ae S (transferOp S β ((transferOpNorm E)^[k] φ)),
      obsToL2_coeFn_ae S (transferOpNorm E ((transferOpNorm E)^[k] φ))] with U h1 h2 h3
    rw [h1, Pi.smul_apply, h2, h3]
    rfl

/-- **`HasTransferGap L β m` implies uniform exponential correlator decay on `denseGaugeInvOrthSet L β`:**
for every `x ∈ denseGaugeInvOrthSet L β` and EVERY `n : ℕ`,
  `corr (spatialTorus3D L) (canonicalPrincipalEigenpair _ β) x n ≤ ‖x‖ ^ 2 * Real.exp (-m) ^ n`. -/
theorem hasTransferGap_corr_le {L : ℕ} [NeZero L] {β m : ℝ}
    (hGap : HasTransferGap L β m)
    {x : physSubspace (spatialTorus3D L)} (hx : x ∈ denseGaugeInvOrthSet L β) (n : ℕ) :
    corr (spatialTorus3D L) (canonicalPrincipalEigenpair (spatialTorus3D L) β) x n ≤
      ‖x‖ ^ 2 * Real.exp (-m) ^ n := by
  let S := spatialTorus3D L
  let E := canonicalPrincipalEigenpair S β
  rcases hx with ⟨φ, hφ_inv, hφ_orth, hx1⟩
  have hiter := (transferOpNorm_iter_bound hGap φ hφ_inv hφ_orth n).2.2
  have hpow := physTransferOpL2_pow_obsToL2 E φ x hx1 n
  unfold corr
  rw [Submodule.coe_inner, ← real_inner_smul_right, hpow]
  have hcs : ⟪x.1, obsToL2 S ((transferOpNorm E)^[n] φ)⟫ ≤
      ‖x.1‖ * ‖obsToL2 S ((transferOpNorm E)^[n] φ)‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hnorm_eq : ∀ g : BoundedMeasurableObs (SpatialConfig S),
      ‖obsToL2 S g‖ = l2Norm (sliceHaar S) g := fun g => by
    have hsq : ‖obsToL2 S g‖ ^ 2 = l2Norm (sliceHaar S) g ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, obsToL2_inner, l2Norm,
        Real.sq_sqrt (l2NormSq_nonneg _ _)]
      unfold l2Inner l2NormSq
      exact integral_congr_ae (.of_forall fun U => by ring)
    have h1 := norm_nonneg (obsToL2 S g)
    have h2 := l2Norm_nonneg (sliceHaar S) g
    nlinarith
  have hx_norm : ‖x.1‖ = l2Norm (sliceHaar S) φ := by rw [hx1, hnorm_eq]
  calc ⟪x.1, obsToL2 S ((transferOpNorm E)^[n] φ)⟫
      ≤ ‖x.1‖ * ‖obsToL2 S ((transferOpNorm E)^[n] φ)‖ := hcs
    _ = ‖x.1‖ * l2Norm (sliceHaar S) ((transferOpNorm E)^[n] φ) := by rw [hnorm_eq]
    _ ≤ ‖x.1‖ * (Real.exp (-m) ^ n * l2Norm (sliceHaar S) φ) :=
        mul_le_mul_of_nonneg_left hiter (norm_nonneg _)
    _ = ‖x‖ ^ 2 * Real.exp (-m) ^ n := by
        rw [← hx_norm]; change ‖x.1‖ * (Real.exp (-m) ^ n * ‖x.1‖) = ‖x.1‖ ^ 2 * Real.exp (-m) ^ n
        ring

/-! ## 2. Crossword Match #1 + #2: `PhysicalMassGap` + S4 Clustering → Continuum OS & Hamiltonian Gap -/

/-- **End-to-End Continuum OS + Continuous-Time Semigroup & Hamiltonian Form Mass Gap:**
snaps `GroundedMassGapTop.PhysicalMassGap` + S4 Wave 4's `wilson_blockAvgPlaq_expClustering_to_continuum_decay`
+ `ContinuumOSHamiltonianAndSpectralGapBridge.continuum_semigroup_and_hamiltonian_mass_gap`
along the exact two-loop asymptotic-scaling lattice spacing `a_k = asymptoticSpacing (β k)`. -/
theorem groundedMassGap_expClustering_to_continuum_os_and_hamiltonian
    (hPMG : PhysicalMassGap)
    (L : ℕ → ℕ) [∀ k, NeZero (L k)] {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    (hβ_top : Tendsto β atTop atTop)
    (ha_zero : Tendsto (fun k => asymptoticSpacing (β k)) atTop (nhds 0))
    (hL3 : ∀ᶠ k in atTop, 3 ≤ L k)
    (hL_phys : ∀ ℓ₀ : ℝ, 0 < ℓ₀ → ∀ᶠ k in atTop, ℓ₀ ≤ (L k : ℝ) * asymptoticSpacing (β k))
    (d : ℕ → Fin 3) (B : ∀ k, Finset (spatialTorus3D (L k)).Plaq)
    (hBne : ∀ k, 0 < (B k).card) (hB : ∀ k, ∀ q ∈ B k, q.2 = d k)
    (hChi : ∀ k, 0 < blockPlaqSusceptibility (spatialTorus3D (L k))
      (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) (B k))
    {σ b K μ C_diag : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K)
    (hμ : 0 < μ) (hC : 0 ≤ C_diag)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (∀ p ∈ B k, ∀ q ∈ B k,
        |dirichletPairing (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k))
          (smearedSinglePlaqVec (spatialTorus3D (L k))
            (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D (L k))
            (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) 0 0 q)| ≤
        (C_diag / β k) * Real.exp (-μ * (plaqDist3D p q : ℝ))) ∧
      ((C_diag * torusSumConst3D μ) /
        (β k * blockPlaqSusceptibility (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) (B k)) ≤
        K * asymptoticSpacing (β k))) :
    let a := fun k => asymptoticSpacing (β k)
    let S := fun k => spatialTorus3D (L k)
    let E := fun k => canonicalPrincipalEigenpair (S k) (β k)
    let v := fun k => blockAvgPlaqVec (S k) (E k) (B k)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (M : ℝ) (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      0 < M ∧
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            Real.exp (-2 * (2 * K) * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t →
        Tendsto (fun k => ContinuumSchwingerLimitAndMassGap.S_phys a S_lat (φ k) t)
          atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-M * t)) ∧
      (∃ ψ_exc : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
        (1 / 4 : ℝ) ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumSchwingerLimitAndMassGap.ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ {Ω_cont}) ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ t : ℝ, 0 ≤ t → S_cont t = laplaceCorr ν t) →
        vacMass ν = 1 →
        ν (Set.Ioo 0 M) = 0 ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f)) := by
  obtain ⟨M, ℓ₀, hM, hℓ₀, β₀, hGapAll⟩ := hPMG
  have hβ_ev : ∀ᶠ k in atTop, β₀ ≤ β k := hβ_top (Filter.Ici_mem_atTop β₀)
  have hEv : ∀ᶠ k in atTop,
      β₀ ≤ β k ∧ 3 ≤ L k ∧ ℓ₀ ≤ (L k : ℝ) * asymptoticSpacing (β k) :=
    hβ_ev.and (hL3.and (hL_phys ℓ₀ hℓ₀))
  have hJoint' : ∃ᶠ k : ℕ in atTop,
      (∀ p ∈ B k, ∀ q ∈ B k,
        |dirichletPairing (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k))
          (smearedSinglePlaqVec (spatialTorus3D (L k))
            (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) 0 0 p)
          (smearedSinglePlaqVec (spatialTorus3D (L k))
            (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) 0 0 q)| ≤
        (C_diag / β k) * Real.exp (-μ * (plaqDist3D p q : ℝ))) ∧
      ((C_diag * torusSumConst3D μ) /
        (β k * blockPlaqSusceptibility (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) (B k)) ≤
        K * asymptoticSpacing (β k)) ∧
      (∀ x ∈ denseGaugeInvOrthSet (L k) (β k),
        ⟪psi0Phys (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)), x⟫ = 0 →
        x ∈ closure (denseGaugeInvOrthSet (L k) (β k))) ∧
      (∀ x ∈ denseGaugeInvOrthSet (L k) (β k), ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (spatialTorus3D (L k))
          (canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k)) x (1 + n) ≤
        C * (Real.exp (-M * asymptoticSpacing (β k))) ^ n) := by
    refine (hJoint.and_eventually hEv).mono fun k ⟨⟨hCl, hSu⟩, hβk, hLk3, hLkp⟩ => ?_
    have hGap_k : HasTransferGap (L k) (β k) (M * asymptoticSpacing (β k)) :=
      hGapAll (β k) hβk (L k) hLk3 hLkp
    refine ⟨hCl, hSu, fun x hx => denseGaugeInvOrthSet_orth (L k) (β k) hx,
      fun x hx => denseGaugeInvOrthSet_dense (L k) (β k) hx, fun x hx => ?_⟩
    refine ⟨‖x‖ ^ 2, Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)⟩
    have hdec := hasTransferGap_corr_le hGap_k hx (1 + n)
    have hle1 : Real.exp (-(M * asymptoticSpacing (β k))) ^ (1 + n) ≤
        Real.exp (-M * asymptoticSpacing (β k)) ^ n := by
      rw [pow_add, pow_one, neg_mul]
      have hexp_le : Real.exp (-(M * asymptoticSpacing (β k))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM.le (asymptoticSpacing_pos (hβ k)).le))
      calc Real.exp (-(M * asymptoticSpacing (β k))) * Real.exp (-(M * asymptoticSpacing (β k))) ^ n
          ≤ 1 * Real.exp (-(M * asymptoticSpacing (β k))) ^ n :=
            mul_le_mul_of_nonneg_right hexp_le (pow_nonneg (Real.exp_pos _).le n)
        _ = Real.exp (-(M * asymptoticSpacing (β k))) ^ n := one_mul _
    exact hdec.trans (mul_le_mul_of_nonneg_left hle1 (sq_nonneg _))
  obtain ⟨φ, S_cont, hRP, hφ_mono, hSurv, hConv, hDec, hExc, hNotOne⟩ :=
    wilson_blockAvgPlaq_expClustering_to_continuum_decay L hβ
      (fun k => canonicalPrincipalEigenpair (spatialTorus3D (L k)) (β k))
      d B hBne hB hChi (fun k => denseGaugeInvOrthSet (L k) (β k)) (fun _ => 1)
      hσ hb hK hμ hC hM (fun k => asymptoticSpacing_pos (hβ k)) ha_zero
      (fun _ => le_rfl) hJoint'
  refine ⟨M, φ, S_cont, hRP, hM, hφ_mono, hSurv, hConv, hDec, hExc, hNotOne, ?_⟩
  intro ν _ hsupp hRep hVac
  refine continuum_semigroup_and_hamiltonian_mass_gap hsupp (by norm_num : (0 : ℝ) ≤ 4) hM ?_
  intro t ht
  rw [← hRep t ht, hVac]
  exact (le_abs_self _).trans (hDec t ht)

/-! ## 3. Crossword Match #3: 100% Zero-Hypothesis Fixed-`β` Spectral-Measure Hamiltonian Gap -/

private theorem groundNormalizedWilsonTransfer_pow_apply (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u : physSubspace S) :
    ∀ s : ℕ, ((groundNormalizedWilsonTransfer S E) ^ s) u =
      (E.r0⁻¹ ^ s) • ((physTransferOpL2 S β ^ s) u) := by
  intro s
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih, map_smul]
    change E.r0⁻¹ ^ k • (E.r0⁻¹ • physTransferOpL2 S β ((physTransferOpL2 S β ^ k) u)) = _
    rw [smul_smul, mul_comm]

private theorem groundNormalizedWilsonTransfer_selfAdjoint (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u w : physSubspace S) :
    ⟪groundNormalizedWilsonTransfer S E u, w⟫ = ⟪u, groundNormalizedWilsonTransfer S E w⟫ := by
  change ⟪E.r0⁻¹ • physTransferOpL2 S β u, w⟫ = ⟪u, E.r0⁻¹ • physTransferOpL2 S β w⟫
  simp only [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right]
  congr 1
  exact transferOpL2_selfAdjoint S β u.1 w.1

private theorem groundNormalizedWilsonTransfer_pow_symm (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u : physSubspace S) :
    ∀ (i j : ℕ), ⟪u, ((groundNormalizedWilsonTransfer S E) ^ (i + j)) u⟫ =
      ⟪((groundNormalizedWilsonTransfer S E) ^ i) u,
        ((groundNormalizedWilsonTransfer S E) ^ j) u⟫ := by
  intro i
  induction i with
  | zero => intro j; simp
  | succ i' ih =>
    intro j
    have h1 : i' + 1 + j = i' + (j + 1) := by omega
    rw [h1, ih (j + 1), pow_succ', pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, groundNormalizedWilsonTransfer_selfAdjoint]

/-- **100% Zero-Hypothesis Infinite-Volume Spectral-Measure OS Semigroup & Hamiltonian Mass Gap
on `0 < β < 1 / 7`:**
combines `GroundedMassGapTop.ir_transferGap` (`StrongCouplingTransferGapClosure`) with S4 Wave 2's
volume-uniform plaquette variance floor `smearedSinglePlaqVec_bare_norm_sq_ge_uniform` inside
`ContinuumOSHamiltonianAndSpectralGapBridge.continuum_subsequence_spectral_measure_mass_gap`.
ZERO external hypotheses — holds for every `0 < β < 1 / 7`! -/
theorem strongCoupling_unconditional_spectral_measure_hamiltonian_gap
    {β : ℝ} (hβ : 0 < β) (h7 : 7 * β < 1) :
    let L : ℕ → ℕ := fun k => k + 3
    let S_sl : ℕ → SpatialSlice := fun k => spatialTorus3D (L k)
    let E : ∀ k, PrincipalEigenpair (S_sl k) β := fun k => canonicalPrincipalEigenpair (S_sl k) β
    let p0 : ∀ k, (S_sl k).Plaq := fun _ => ((0, 0, 0), 0)
    let v : ∀ k, physSubspace (S_sl k) := fun k => smearedSinglePlaqVec (S_sl k) (E k) 0 0 (p0 k)
    let S_corr : ℕ → ℕ → ℝ := fun k t => corr (S_sl k) (E k) (v k) t
    let M_lat : ℝ := -Real.log (7 * β)
    0 < M_lat ∧
    ∃ (φ : ℕ → ℕ) (S_cont : ℕ → ℝ),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S_corr (φ j) t) atTop (𝓝 (S_cont t))) ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ t : ℕ, S_cont t = laplaceCorr ν (t : ℝ)) →
        vacMass ν = 0 →
        ν (Set.Ioo 0 M_lat) = 0 ∧
        0 < ν (Set.Ici M_lat) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_lat * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M_lat * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f) := by
  let L : ℕ → ℕ := fun k => k + 3
  let S_sl : ℕ → SpatialSlice := fun k => spatialTorus3D (L k)
  let E : ∀ k, PrincipalEigenpair (S_sl k) β := fun k => canonicalPrincipalEigenpair (S_sl k) β
  let p0 : ∀ k, (S_sl k).Plaq := fun k => ((0, 0, 0), 0)
  let v : ∀ k, physSubspace (S_sl k) := fun k => smearedSinglePlaqVec (S_sl k) (E k) 0 0 (p0 k)
  let S_corr : ℕ → ℕ → ℝ := fun k t => corr (S_sl k) (E k) (v k) t
  let M_lat : ℝ := -Real.log (7 * β)
  have hM_pos : 0 < M_lat := neg_pos.mpr (Real.log_neg (by positivity) h7)
  have hη_pos : 0 < projectedPivotRadius β ^ 2 / 2 :=
    div_pos (pow_pos (projectedPivotRadius_pos hβ.le) 2) (by norm_num)
  -- Each `v k` lies in `denseGaugeInvOrthSet (L k) β` with `‖v k‖² ≤ 1`
  have hv_mem : ∀ k, v k ∈ denseGaugeInvOrthSet (L k) β := by
    intro k
    let f := smearedSpatialPlaquetteObs (S_sl k) 0 0 (p0 k)
    let c := l2Inner (sliceHaar (S_sl k)) (mulObs (S_sl k) f (E k).ψ0) (E k).ψ0
    let φ : BoundedMeasurableObs (SpatialConfig (S_sl k)) := mulObs (S_sl k) f (E k).ψ0 - c • (E k).ψ0
    refine ⟨φ, ?_, ?_, ?_⟩
    · intro g U
      change f (gaugeAct _ g U) * (E k).ψ0 (gaugeAct _ g U) - c * (E k).ψ0 (gaugeAct _ g U) =
        f U * (E k).ψ0 U - c * (E k).ψ0 U
      rw [smearedSpatialPlaquetteObs_gaugeInvariant (S_sl k) 0 0 (p0 k) g U,
        canonicalPrincipalEigenpair_gaugeInvariant (S_sl k) β g U]
    · unfold φ
      rw [l2Inner_sub_left, l2Inner_smul_left]
      have hnorm : l2Inner (sliceHaar (S_sl k)) (E k).ψ0 (E k).ψ0 = 1 := by
        have h := (E k).norm_sq_eq_one
        unfold l2NormSq at h
        simpa only [l2Inner, sq] using h
      rw [hnorm, mul_one, sub_self]
    · -- `v k = centeredMark f = obsToL2 (mulObs f ψ0 - c • ψ0)`
      have hvc : ⟪psi0Phys (S_sl k) (E k),
          sliceMulPhysOp (S_sl k) f (smearedSpatialPlaquetteObs_gaugeInvariant (S_sl k) 0 0 (p0 k))
            (psi0Phys (S_sl k) (E k))⟫ = c := by
        change ⟪obsToL2 (S_sl k) (E k).ψ0, sliceMulOpL2 (S_sl k) f (obsToL2 (S_sl k) (E k).ψ0)⟫ = c
        rw [sliceMulOpL2_obsToL2, obsToL2_inner, l2Inner_comm]
      change sliceMulOpL2 (S_sl k) f (obsToL2 (S_sl k) (E k).ψ0) -
          ⟪psi0Phys (S_sl k) (E k), sliceMulPhysOp (S_sl k) f
            (smearedSpatialPlaquetteObs_gaugeInvariant (S_sl k) 0 0 (p0 k))
            (psi0Phys (S_sl k) (E k))⟫ • obsToL2 (S_sl k) (E k).ψ0 = obsToL2 (S_sl k) φ
      rw [hvc, sliceMulOpL2_obsToL2]
      apply Lp.ext
      filter_upwards [obsToL2_coeFn_ae (S_sl k) φ, obsToL2_coeFn_ae (S_sl k) (mulObs (S_sl k) f (E k).ψ0),
        obsToL2_coeFn_ae (S_sl k) (E k).ψ0,
        Lp.coeFn_sub (obsToL2 (S_sl k) (mulObs (S_sl k) f (E k).ψ0)) (c • obsToL2 (S_sl k) (E k).ψ0),
        Lp.coeFn_smul c (obsToL2 (S_sl k) (E k).ψ0)] with U h1 h2 h3 h4 h5
      rw [h4, Pi.sub_apply, h2, h5, Pi.smul_apply, h3, h1]
      rfl
  have hv_norm_le : ∀ k, ‖v k‖ ^ 2 ≤ 1 := by
    intro k
    change ‖smearedSinglePlaqVec (S_sl k) (E k) 0 0 (p0 k)‖ ^ 2 ≤ 1
    unfold smearedSinglePlaqVec
    rw [centeredMark_norm_sq_eq_groundState_variance]
    let f := smearedSpatialPlaquetteObs (S_sl k) 0 0 (p0 k)
    have hvar_le : variance (fun U => f U) (groundStateMeasure (E k)) ≤
        ∫ U, (f U) ^ 2 ∂(groundStateMeasure (E k)) :=
      variance_le_expectation_sq f.measurable'.aestronglyMeasurable
    refine hvar_le.trans ?_
    calc ∫ U, (f U) ^ 2 ∂(groundStateMeasure (E k))
        ≤ ∫ _U, (1 : ℝ) ∂(groundStateMeasure (E k)) := by
          refine integral_mono ?_ (integrable_const 1) fun U => ?_
          · refine Integrable.of_bound (f.measurable'.pow_const 2).aestronglyMeasurable 1
              (Eventually.of_forall fun U' => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have h1 : |f U'| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc _)
            nlinarith [abs_nonneg (f U')]
          · rw [← sq_abs]
            have h1 : |f U| ≤ 1 := abs_le.mpr (halfReTr_mem_Icc _)
            nlinarith [abs_nonneg (f U)]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  -- Reflection positivity of `S_corr k` (from `physTransferOpL2` symmetry & positivity)
  have hcorr_eq : ∀ k t : ℕ, S_corr k t =
      ⟪v k, ((groundNormalizedWilsonTransfer (S_sl k) (E k)) ^ t) (v k)⟫ := by
    intro k t
    unfold S_corr corr
    rw [groundNormalizedWilsonTransfer_pow_apply]
    simp only [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]
  have hRP : ∀ (k n : ℕ) (a : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j * S_corr k (i.1 + j.1) := by
    intro k n a
    let T_op := groundNormalizedWilsonTransfer (S_sl k) (E k)
    have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, a i * a j * S_corr k (i.1 + j.1) =
        ‖∑ i : Fin n, a i • (T_op ^ i.1) (v k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, Submodule.coe_smul,
        real_inner_smul_right, ← Submodule.coe_inner, hcorr_eq k (i.1 + j.1),
        groundNormalizedWilsonTransfer_pow_symm (S_sl k) (E k) (v k) i.1 j.1]
      ring
    rw [hsum_eq]
    exact sq_nonneg _
  -- Nonnegativity of `S_corr k t` (since `β > 0` implies `physTransferOpL2` is positive semidefinite)
  have hS_nonneg : ∀ k t : ℕ, 0 ≤ S_corr k t := by
    intro k t
    let T_op := groundNormalizedWilsonTransfer (S_sl k) (E k)
    rw [hcorr_eq k t]
    rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [groundNormalizedWilsonTransfer_pow_symm (S_sl k) (E k) (v k) m m,
        real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    · rw [show 2 * m + 1 = m + (m + 1) by omega,
        groundNormalizedWilsonTransfer_pow_symm (S_sl k) (E k) (v k) m (m + 1),
        pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      change 0 ≤ ⟪(T_op ^ m) (v k), (E k).r0⁻¹ • physTransferOpL2 (S_sl k) β ((T_op ^ m) (v k))⟫
      rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr (E k).r0_pos.le)
        (transferOpL2_inner_nonneg (S_sl k) hβ.le ((T_op ^ m) (v k)).1)
  -- Exponential decay from `ir_transferGap hβ h7 (L k) (by omega)`
  have hDecay : ∀ k t : ℕ, |S_corr k t - (0 : ℝ) ^ 2| ≤ 1 * Real.exp (-M_lat * (t : ℝ)) := by
    intro k t
    rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero, abs_of_nonneg (hS_nonneg k t), one_mul]
    have hGap := ir_transferGap hβ h7 (L k) (by dsimp [L]; omega : 3 ≤ L k)
    have hle := hasTransferGap_corr_le hGap (hv_mem k) t
    have hexp_eq : Real.exp (-M_lat) ^ t = Real.exp (-M_lat * (t : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc S_corr k t ≤ ‖v k‖ ^ 2 * Real.exp (-M_lat) ^ t := hle
      _ ≤ 1 * Real.exp (-M_lat) ^ t :=
          mul_le_mul_of_nonneg_right (hv_norm_le k) (pow_nonneg (Real.exp_pos _).le t)
      _ = Real.exp (-M_lat * (t : ℝ)) := by rw [one_mul, hexp_eq]
  have hS_bd : ∀ k t : ℕ, |S_corr k t| ≤ 1 := fun k t => by
    have h1 := hDecay k t
    rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero, one_mul] at h1
    exact h1.trans (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) t]))
  -- Volume-uniform non-triviality at `t₀ = 0` from Wave 2's `smearedSinglePlaqVec_bare_norm_sq_ge_uniform`!
  have hNonTriv : ∀ k : ℕ, projectedPivotRadius β ^ 2 / 2 ≤ S_corr k 0 - (0 : ℝ) ^ 2 := by
    intro k
    rw [zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    change projectedPivotRadius β ^ 2 / 2 ≤ corr (S_sl k) (E k) (v k) 0
    rw [corr_zero]
    exact smearedSinglePlaqVec_bare_norm_sq_ge_uniform (by dsimp [L]; omega : 2 ≤ L k) hβ.le (E k) (p0 k)
  obtain ⟨φ, S_cont, c_cont, hφ_mono, hS_lim, hc_lim, hSpec⟩ :=
    continuum_subsequence_spectral_measure_mass_gap S_corr (fun _ => (0 : ℝ)) 1 1 M_lat
      (projectedPivotRadius β ^ 2 / 2) 0 hM_pos hη_pos hS_bd (fun _ => by norm_num)
      hRP (by simpa using hRP) hDecay hNonTriv
  have hc0 : c_cont = 0 := tendsto_nhds_unique hc_lim tendsto_const_nhds
  refine ⟨hM_pos, φ, S_cont, hφ_mono, hS_lim, fun ν _ hsupp hRep hVac => ?_⟩
  exact hSpec ν hsupp hRep (by rw [hc0, zero_pow (by norm_num : 2 ≠ 0), hVac])

#print axioms denseGaugeInvOrthSet_orth
#print axioms denseGaugeInvOrthSet_dense
#print axioms hasTransferGap_corr_le
#print axioms groundedMassGap_expClustering_to_continuum_os_and_hamiltonian
#print axioms strongCoupling_unconditional_spectral_measure_hamiltonian_gap

end MathIR.YM.SU2ContinuumCrosswordBridge
