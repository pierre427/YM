import MathIR.YM.SU2WilsonCofinalContinuumBridge

/-!
  MathIR/YM/SU2WilsonSlabSurvivalToContinuumBridge.lean
  -----------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Wires two concrete physical-time survival criteria directly into the reconciled
  continuum consumer `SU2WilsonCofinalContinuum`:

  1. **Separated spatial-plaquette slab ratio → continuum limit**
     (`separated_slab_cov_ratio_to_window_bound`,
      `wilson_separated_slab_ratio_to_continuum_decay_of_frequently_joint`):
     Using antitonicity of the canonical centered Wilson correlator `corr S E v`
     (`corr_antitone`), the stationary separated-slab covariance
     `separatedSlabCov S E v w shift = ∑_{s < w} ∑_{t < w} corr S E v (shift + t - s)`
     (matching C42.1-extra's windows `[0, w)` and `[2w, 3w)` at `w = 2 * m`, `shift = 4 * m`)
     brackets the point-to-point window correlators:
       `(2m)^2 * corr v (6m) ≤ separatedSlabCov v (2m) (4m)`
       `separatedSlabCov v (2m) (8m + 2p) ≤ (2m)^2 * corr v (6m + 2p)`.
     Hence any cutoff-uniform lower bound on the scale-invariant slab ratio
     `separatedSlabCov v (2m) (8m + 2p) / separatedSlabCov v (2m) (4m) ≥ exp(-K * (2p) * a)`
     supplies the exact window premise of
     `wilson_window_readout_to_continuum_decay_of_frequently_joint` (with `r = 3m`),
     yielding the reflection-positive continuum Schwinger function `S_cont`,
     exponential decay `|S_cont t - 1| ≤ 4 exp(-mass * t)`, and nonvanishing excited
     state `1/4 ≤ ‖ψ_exc‖^2`.

  2. **One-step Dirichlet energy → `O(1/a)` survival & continuum limit**
     (`dirichlet_energy_to_first_effective_mass`,
      `wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint`):
     For any centered vector `v ⊥ Ω`, a one-step Dirichlet energy bound
     `⟪v, v - T v⟫ ≤ K * a * ‖v‖^2` with `K * a ≤ 1/2` implies
     `exp(-(2*K) * a) * corr v 0 ≤ corr v 1` via the elementary inequality
     `exp(-2x) ≤ 1 - x` on `[0, 1/2]`, feeding directly into
     `wilson_prepared_readout_to_continuum_decay_of_first_effective_mass`.

  `what_it_does_not_establish`:
  - Does NOT prove the quantitative slab-ratio or Dirichlet-energy lower bound along a
    weak-coupling trajectory `β(a) → ∞` (equivalent to proving a diverging correlation
    length `ξ(β) ≥ 1 / (K a(β)) → ∞`).
  - Does NOT bound the thermal-cylinder error between periodic-box covariances (C42.1-extra)
    and stationary ground-state covariances.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.ContinuumSchwingerLimitAndMassGap
open MathIR.YM.SU2WilsonKLSusceptibility (corr corr_zero rate weight corr_succ_eq_spectral)
open MathIR.YM.SU2WilsonCofinalContinuum

namespace MathIR.YM.SU2WilsonSlabSurvivalToContinuum

/-! ## 1. Antitonicity and nonnegativity of `corr` for centered vectors -/

private theorem rate_mem_Icc (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (j : physPosIdx S hβ) :
    0 ≤ rate S hβ E j ∧ rate S hβ E j ≤ 1 := by
  dsimp [rate]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg j.property.le E.r0_pos.le,
      (div_le_one E.r0_pos).2
        (((physTransferOpL2_spectral S hβ).2.2.1 (Nat.zero_le j.val)).trans_eq
          (physEigenval_zero_eq_r0 S hβ E).1)⟩

private theorem summable_rate_pow_weight (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S) (k : ℕ) :
    Summable (fun j => rate S hβ E j ^ k * weight S hβ v j) :=
  (physTransferOpL2_endpoint_parseval_split S hβ v).1.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg (rate_mem_Icc S hβ E j).1 k) (sq_nonneg _))
    (fun j =>
      mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (n := k) (rate_mem_Icc S hβ E j).1 (rate_mem_Icc S hβ E j).2))

/-- Centered canonical Wilson correlators are nonnegative at every lag `n : ℕ`. -/
theorem corr_nonneg (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (n : ℕ) :
    0 ≤ corr S E v n := by
  cases n with
  | zero =>
    rw [corr_zero]
    exact sq_nonneg _
  | succ k =>
    rw [corr_succ_eq_spectral S hβ E v hv k]
    exact tsum_nonneg fun j =>
      mul_nonneg (pow_nonneg (rate_mem_Icc S hβ E j).1 (k + 1)) (sq_nonneg _)

/-- Centered canonical Wilson correlators are non-increasing in lattice lag. -/
theorem corr_antitone (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) :
    Antitone (corr S E v) := by
  refine antitone_nat_of_succ_le fun n => ?_
  cases n with
  | zero =>
    rw [corr_zero, corr_succ_eq_spectral S hβ E v hv 0]
    have hle :
        (∑' j, rate S hβ E j ^ 1 * weight S hβ v j) ≤ ∑' j, weight S hβ v j :=
      (summable_rate_pow_weight S hβ E v 1).tsum_le_tsum
        (fun j => by
          rw [pow_one]
          exact mul_le_of_le_one_left (sq_nonneg _) (rate_mem_Icc S hβ E j).2)
        (physTransferOpL2_endpoint_parseval_split S hβ v).1
    exact hle.trans (physTransferOpL2_endpoint_parseval_split S hβ v).2.1
  | succ k =>
    rw [corr_succ_eq_spectral S hβ E v hv (k + 1), corr_succ_eq_spectral S hβ E v hv k]
    exact (summable_rate_pow_weight S hβ E v (k + 2)).tsum_le_tsum
      (fun j =>
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (rate_mem_Icc S hβ E j).1 (rate_mem_Icc S hβ E j).2 (by omega))
          (sq_nonneg _))
      (summable_rate_pow_weight S hβ E v (k + 1))

/-! ## 2. Separated spatial-plaquette slab covariance and antitonicity bracket -/

/-- Stationary connected covariance between two time-slabs `[0, w)` and `[shift, shift + w)`
of width `w` separated by `shift`, expressed directly in terms of `corr S E v`. -/
def separatedSlabCov (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (v : physSubspace S) (w shift : ℕ) : ℝ :=
  ∑ s ∈ Finset.range w, ∑ t ∈ Finset.range w, corr S E v (shift + t - s)

theorem separatedSlabCov_nonneg (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (w shift : ℕ) :
    0 ≤ separatedSlabCov S E v w shift :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => corr_nonneg S hβ E v hv _

/-- Lower bound on the short separated slab `[0, 2m)` vs `[4m, 6m)` (matching C42.1-extra's
`[0, w)` and `[2w, 3w)` with `w = 2m`): every lag lies in `[2m + 1, 6m - 1] ≤ 6m`. -/
theorem short_slab_cov_ge_corr (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (m : ℕ) :
    ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + 3 * m) ≤
      separatedSlabCov S E v (2 * m) (4 * m) := by
  unfold separatedSlabCov
  have hterm : ∀ s ∈ Finset.range (2 * m), ∀ t ∈ Finset.range (2 * m),
      corr S E v (3 * m + 3 * m) ≤ corr S E v (4 * m + t - s) := by
    intro s hs t ht
    rw [Finset.mem_range] at hs ht
    exact corr_antitone S hβ E v hv (by omega)
  have hsum := Finset.sum_le_sum fun s hs =>
    Finset.sum_le_sum fun t ht => hterm s hs t ht
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcast : ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + 3 * m) =
      ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * corr S E v (3 * m + 3 * m)) := by ring
  rw [hcast]
  exact hsum

/-- Upper bound on the long separated slab `[0, 2m)` vs `[8m + 2p, 10m + 2p)`:
every lag lies in `[6m + 2p + 1, 10m + 2p - 1] ≥ 6m + 2p`. -/
theorem long_slab_cov_le_corr (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (m p : ℕ) :
    separatedSlabCov S E v (2 * m) (8 * m + (p + p)) ≤
      ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + (p + p) + 3 * m) := by
  unfold separatedSlabCov
  have hterm : ∀ s ∈ Finset.range (2 * m), ∀ t ∈ Finset.range (2 * m),
      corr S E v (8 * m + (p + p) + t - s) ≤ corr S E v (3 * m + (p + p) + 3 * m) := by
    intro s hs t ht
    rw [Finset.mem_range] at hs ht
    exact corr_antitone S hβ E v hv (by omega)
  have hsum := Finset.sum_le_sum fun s hs =>
    Finset.sum_le_sum fun t ht => hterm s hs t ht
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcast : ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + (p + p) + 3 * m) =
      ((2 * m : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * corr S E v (3 * m + (p + p) + 3 * m)) := by ring
  rw [hcast]
  exact hsum

/-- **Exact separated-slab ratio bracket into `0a70c6ccd`:**
A lower bound on the scale-invariant ratio of two strictly separated slab covariances
(`shift = 8m + 2p` over `shift = 4m`, width `2m > 0`) supplies the exact window premise
`0 < corr v (3m + 3m)` and `exp(-K * (2p) * a) * corr v (3m + 3m) ≤ corr v (3m + 2p + 3m)`. -/
theorem separated_slab_cov_ratio_to_window_bound (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) {m p : ℕ} (hm : 0 < m) {a K : ℝ}
    (hPos : 0 < separatedSlabCov S E v (2 * m) (8 * m + (p + p)))
    (hRatio : Real.exp (-K * ((p + p : ℕ) : ℝ) * a) *
        separatedSlabCov S E v (2 * m) (4 * m) ≤
        separatedSlabCov S E v (2 * m) (8 * m + (p + p))) :
    0 < corr S E v (3 * m + 3 * m) ∧
      Real.exp (-K * ((p + p : ℕ) : ℝ) * a) * corr S E v (3 * m + 3 * m) ≤
        corr S E v (3 * m + (p + p) + 3 * m) := by
  have hwPos : 0 < ((2 * m : ℕ) : ℝ) ^ 2 := by positivity
  have hShort := short_slab_cov_ge_corr S hβ E v hv m
  have hLong := long_slab_cov_le_corr S hβ E v hv m p
  have hCorrLongPos : 0 < corr S E v (3 * m + (p + p) + 3 * m) := by
    have h1 : 0 < ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + (p + p) + 3 * m) :=
      hPos.trans_le hLong
    exact pos_of_mul_pos_right h1 hwPos.le
  have hCorrShortPos : 0 < corr S E v (3 * m + 3 * m) :=
    hCorrLongPos.trans_le (corr_antitone S hβ E v hv (by omega))
  refine ⟨hCorrShortPos, ?_⟩
  have hScaled :
      ((2 * m : ℕ) : ℝ) ^ 2 *
        (Real.exp (-K * ((p + p : ℕ) : ℝ) * a) * corr S E v (3 * m + 3 * m)) ≤
      ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + (p + p) + 3 * m) := by
    calc
      ((2 * m : ℕ) : ℝ) ^ 2 *
          (Real.exp (-K * ((p + p : ℕ) : ℝ) * a) * corr S E v (3 * m + 3 * m))
        = Real.exp (-K * ((p + p : ℕ) : ℝ) * a) *
            (((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + 3 * m)) := by ring
      _ ≤ Real.exp (-K * ((p + p : ℕ) : ℝ) * a) *
            separatedSlabCov S E v (2 * m) (4 * m) :=
          mul_le_mul_of_nonneg_left hShort (Real.exp_pos _).le
      _ ≤ separatedSlabCov S E v (2 * m) (8 * m + (p + p)) := hRatio
      _ ≤ ((2 * m : ℕ) : ℝ) ^ 2 * corr S E v (3 * m + (p + p) + 3 * m) := hLong
  exact le_of_mul_le_mul_left hScaled hwPos

/-- **End-to-end separated-slab continuum consumer:**
Wires the separated spatial-plaquette slab covariance ratio directly into
`wilson_window_readout_to_continuum_decay_of_frequently_joint`. -/
theorem wilson_separated_slab_ratio_to_continuum_decay_of_frequently_joint
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag m p : ℕ → ℕ)
    {σ K mass : ℝ} (hσ : 0 < σ) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0)
    (hLag : ∀ k, 1 ≤ lag k) (hm : ∀ k, 0 < m k) (hp : ∀ k, 0 < p k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (0 < separatedSlabCov (S k) (E k) (v k) (2 * m k) (8 * m k + (p k + p k))) ∧
      (Real.exp (-K * ((p k + p k : ℕ) : ℝ) * a k) *
        separatedSlabCov (S k) (E k) (v k) (2 * m k) (4 * m k) ≤
        separatedSlabCov (S k) (E k) (v k) (2 * m k) (8 * m k + (p k + p k))) ∧
      (∀ x ∈ D k, ⟪psi0Phys (S k) (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys (S k) (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        corr (S k) (E k) x (lag k + n) ≤ C * (Real.exp (-mass * a k)) ^ n)) :
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let u := fun k => (T k ^ p k) ((T k ^ (3 * m k)) (v k))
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
  apply wilson_window_readout_to_continuum_decay_of_frequently_joint S hβ E v D lag
    (fun k => 3 * m k) p hσ hK hMass ha ha_zero hv hLag hp
  refine hJoint.mono fun k hk => ?_
  obtain ⟨hPos, hRat, hRest⟩ := hk
  obtain ⟨hW1, hW2⟩ :=
    separated_slab_cov_ratio_to_window_bound (S k) (hβ k) (E k) (v k) (hv k) (hm k) hPos hRat
  exact ⟨hW1, hW2, hRest⟩

/-! ## 3. One-step Dirichlet energy → `O(1/a)` survival and continuum limit -/

/-- One-step Dirichlet energy `⟪v, (I - T) v⟫ = corr v 0 - corr v 1`. -/
def oneStepDirichletEnergy (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (v : physSubspace S) : ℝ :=
  corr S E v 0 - corr S E v 1

theorem oneStepDirichletEnergy_eq_inner (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (v : physSubspace S) :
    oneStepDirichletEnergy S E v =
      ⟪v, v - groundNormalizedWilsonTransfer S E v⟫ := by
  unfold oneStepDirichletEnergy corr groundNormalizedWilsonTransfer
  simp only [pow_zero, one_mul, pow_one, one_apply_eq_self]
  change ⟪v, v⟫ - E.r0⁻¹ * ⟪v, physTransferOpL2 S β v⟫ =
    ⟪v, v - E.r0⁻¹ • physTransferOpL2 S β v⟫
  rw [inner_sub_right]
  congr 1
  symm
  rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]

private theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 0 < 1 + 2 * x := by linarith
  have hExp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x)
    linarith
  have hInv : Real.exp (-2 * x) ≤ (1 + 2 * x)⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    exact inv_anti₀ h1 hExp
  have hAlg : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀' h1]
    nlinarith
  exact hInv.trans hAlg

/-- A one-step Dirichlet energy bound `⟪v, (I - T) v⟫ ≤ K * a * ‖v‖^2` with `K * a ≤ 1/2`
supplies the first-step effective-mass lower bound `exp(-(2*K) * a) * corr v 0 ≤ corr v 1`. -/
theorem dirichlet_energy_to_first_effective_mass (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (v : physSubspace S) {a K : ℝ}
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hSmall : K * a ≤ 1 / 2)
    (hDir : oneStepDirichletEnergy S E v ≤ K * a * corr S E v 0) :
    Real.exp (-(2 * K) * a) * corr S E v 0 ≤ corr S E v 1 := by
  have h0 : 0 ≤ corr S E v 0 := by rw [corr_zero]; exact sq_nonneg _
  have hExp : Real.exp (-(2 * K) * a) ≤ 1 - K * a := by
    rw [show -(2 * K) * a = -2 * (K * a) by ring]
    exact exp_neg_two_mul_le_one_sub (mul_nonneg hK ha) hSmall
  have hMul := mul_le_mul_of_nonneg_right hExp h0
  unfold oneStepDirichletEnergy at hDir
  linarith

/-- **End-to-end Dirichlet-energy continuum consumer:**
Cofinal cutoffs satisfying `⟪v_k, (I - T_k) v_k⟫ ≤ K * a_k * ‖v_k‖^2` and dense late-time
envelopes yield a reflection-positive continuum limit with mass gap `≥ mass` and
nonvanishing excited state `1/4 ≤ ‖ψ_exc‖^2`. -/
theorem wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint
    (S : ℕ → SpatialSlice) {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (S k) (β k)) (v : ∀ k, physSubspace (S k))
    (D : ∀ k, Set (physSubspace (S k))) (lag : ℕ → ℕ)
    {σ b K mass : ℝ} (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hv : ∀ k, ⟪psi0Phys (S k) (E k), v k⟫ = 0) (hv₀ : ∀ k, v k ≠ 0)
    (hLag : ∀ k, 1 ≤ lag k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      (oneStepDirichletEnergy (S k) (E k) (v k) ≤ K * a k * corr (S k) (E k) (v k) 0) ∧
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
            Real.exp (-2 * (2 * K) * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  have hEvSmall : ∀ᶠ k : ℕ in atTop, K * a k ≤ 1 / 2 := by
    have hlim : Tendsto (fun k => K * a k) atTop (nhds (0 : ℝ)) := by
      simpa only [mul_zero] using ha_zero.const_mul K
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h =>
      le_of_lt h
  apply wilson_prepared_readout_to_continuum_decay_of_first_effective_mass S hβ E v D lag
    hσ hb (by positivity : 0 ≤ 2 * K) hMass ha ha_zero hv hv₀ hLag
  refine (hJoint.and_eventually hEvSmall).mono fun k hk => ?_
  exact ⟨dirichlet_energy_to_first_effective_mass (S k) (E k) (v k)
    (ha k).le hK hk.2 hk.1.1, hk.1.2⟩

#print axioms corr_nonneg
#print axioms corr_antitone
#print axioms short_slab_cov_ge_corr
#print axioms long_slab_cov_le_corr
#print axioms separated_slab_cov_ratio_to_window_bound
#print axioms wilson_separated_slab_ratio_to_continuum_decay_of_frequently_joint
#print axioms oneStepDirichletEnergy_eq_inner
#print axioms dirichlet_energy_to_first_effective_mass
#print axioms wilson_dirichlet_energy_to_continuum_decay_of_frequently_joint

end MathIR.YM.SU2WilsonSlabSurvivalToContinuum
