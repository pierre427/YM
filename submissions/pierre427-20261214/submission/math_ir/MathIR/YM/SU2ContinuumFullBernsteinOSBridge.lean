import MathIR.YM.SU2BlockAvgPositiveLagAndBernsteinBridge

/-!
  MathIR/YM/SU2ContinuumFullBernsteinOSBridge.lean
  ------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Crossword Round 4 **Full Continuum Bernstein–Widder, Complete Monotonicity, Positive Excited
  Spectral Weight, & OS Hamiltonian Mass-Gap Bridge** with **zero additional hypotheses** over
  `SU2ContinuumCrosswordBridge.groundedMassGap_expClustering_to_continuum_os_and_hamiltonian`:

  1. **Arbitrary-step subsampled complete monotonicity (`isCompletelyMonotone_corr_mul_step`,
     `isCompletelyMonotone_one_add_corr_mul_step`):**
     For EVERY `SpatialSlice S`, `0 ≤ β`, `E : PrincipalEigenpair S β`, centered vector
     `v ⊥ psi0Phys S E`, and EVERY integer lattice stride `m : ℕ`:
       `IsCompletelyMonotone (fun n : ℕ => corr S E v (n * m))`
       `IsCompletelyMonotone (fun n : ℕ => 1 + corr S E v (n * m))`.

  2. **Prepared-state Schwinger correlator decomposition (`inner_prepared_add_vac_eq`):**
     For any centered vector `u ⊥ psi0Phys S E`, with `ψ = u + psi0Phys S E` and
     `T = groundNormalizedWilsonTransfer S E`:
       `⟪ψ, (T ^ n) ψ⟫ = 1 + corr S E u n` for all `n : ℕ`.
     In particular, if `‖u‖ = 1` then `S_lat 0 = 2` and `1 ≤ S_lat n` for all `n : ℕ`.

  3. **Full Continuum Bernstein–Widder + Complete Monotonicity + Positive Excited Weight +
     OS Hamiltonian Mass-Gap Package (`groundedMassGap_expClustering_to_full_continuum_bernstein_os_package`):**
     Under the EXACT same hypotheses as
     `SU2ContinuumCrosswordBridge.groundedMassGap_expClustering_to_continuum_os_and_hamiltonian`
     (zero new hypotheses!), along the asymptotic-scaling continuum limit
     `a_k = asymptoticSpacing (β k) → 0`:
     - `S_cont 0 = 2` and `1 ≤ S_cont t` (strict all-lag positivity `0 < S_cont t`) for all `t ≥ 0`;
     - **Continuum complete monotonicity at every physical time step `δ > 0`:**
       `∀ δ : ℝ, 0 < δ → IsCompletelyMonotone (fun n : ℕ => S_cont ((n : ℝ) * δ))`
       (and in particular `IsCompletelyMonotone (fun n : ℕ => S_cont (n : ℝ))`);
     - **Bernstein–Widder weak moment convergence:**
       `∀ m : ℕ, Tendsto (fun N => ∫ x, x ^ m ∂(bernsteinMeasure (fun n => S_cont (n : ℝ)) N))
         atTop (𝓝 (S_cont (m : ℝ)))`;
     - **Spectral-measure uniqueness:** any two finite measures `ν₁, ν₂` on `[0, ∞)` representing
       `S_cont` on `ℕ` agree on all continuous functions of `e^{-E}` and on `laplaceCorr` for
       every `t ≥ 0`;
     - **Spectral gap, exact excited spectral weight, OS semigroup contraction, & Hamiltonian gap:**
       for every finite measure `ν` on `[0, ∞)` with `∀ n : ℕ, S_cont (n : ℝ) = laplaceCorr ν (n : ℝ)`
       and `vacMass ν = 1`:
       - `ν (Set.Ioo 0 M) = 0`,
       - `ν (Set.Ici M) = 1` and `0 < ν (Set.Ici M)` (ruling out degenerate vacuum-only measures!),
       - `‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M * t) * ‖f‖` for `f ⊥ osVacuum ν`,
       - `M * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f` for `f ⊥ osVacuum ν` in `osHamiltonianFormDomain ν`.

  `what_it_does_not_establish`:
  - Inherits the exact three continuum hypotheses of
    `groundedMassGap_expClustering_to_continuum_os_and_hamiltonian`:
    `PhysicalMassGap`, off-diagonal temporal-jump spatial clustering, and block plaquette
    susceptibility growth `β * χ_B ≥ C / (K a)` along `β_k → ∞`. Proving those at weak coupling
    remains the open 4D continuum Yang–Mills problem.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory Set
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap (canonicalPrincipalEigenpair)
open MathIR.YM.SU2WilsonKLSusceptibility
  (corr corr_zero rate weight corr_succ_eq_spectral)
open MathIR.YM.WilsonTransferClusteringAndCriticalPath
  (transfer_correlator_lipschitz_of_energy_bound)
open MathIR.YM.SU2WilsonCofinalContinuum
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonBlockAvgDirichlet
open MathIR.YM.SU2WilsonTwoSliceClusteringDirichlet
open MathIR.YM.ContinuumSchwingerLimitAndMassGap
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.ContinuumOSHamiltonianAndSpectralGap
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open MathIR.YM.GroundedMassGapTop
open MathIR.YM.SU2ContinuumCrosswordBridge
open MathIR.YM.SU2StrongCouplingFullOSPackage

namespace MathIR.YM.SU2ContinuumFullBernsteinOSBridge

/-! ## 1. Arbitrary-stride subsampled complete monotonicity of `corr` -/

private theorem cmDiff_const (c : ℝ) (k n : ℕ) :
    cmDiff k (fun _ => c) n = if k = 0 then c else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [cmDiff_succ, ih n, ih (n + 1)]
    cases k <;> simp

/-- **Arbitrary-stride subsampled complete monotonicity of centered Wilson correlators:**
for every `SpatialSlice S`, `0 ≤ β`, `E : PrincipalEigenpair S β`, `v ⊥ psi0Phys S E`,
and EVERY integer stride `m : ℕ`:
  `IsCompletelyMonotone (fun n : ℕ => corr S E v (n * m))`. -/
theorem isCompletelyMonotone_corr_mul_step (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (m : ℕ) :
    IsCompletelyMonotone (fun n : ℕ => corr S E v (n * m)) := by
  cases m with
  | zero =>
    intro k n
    have hconst : (fun i : ℕ => corr S E v (i * 0)) = fun _ => corr S E v 0 := by
      funext i; simp
    rw [hconst, cmDiff_const]
    split_ifs
    · rw [corr_zero]; exact sq_nonneg _
    · exact le_rfl
  | succ m' =>
    let m : ℕ := m' + 1
    let rm : physPosIdx S hβ → ℝ := fun j => rate S hβ E j ^ m
    have hrate : ∀ j : physPosIdx S hβ, 0 ≤ rate S hβ E j ∧ rate S hβ E j ≤ 1 := by
      intro j
      unfold rate
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · refine ⟨div_nonneg ((physTransferOpL2_spectral S hβ).1 j.val) E.r0_pos.le, ?_⟩
        exact (div_le_one E.r0_pos).mpr (by
          have h1 := (physTransferOpL2_spectral S hβ).2.2.1 (Nat.zero_le j.val)
          rw [(physEigenval_zero_eq_r0 S hβ E).1] at h1
          exact h1)
    have hrm : ∀ j : physPosIdx S hβ, 0 ≤ rm j ∧ rm j ≤ 1 := fun j =>
      ⟨pow_nonneg (hrate j).1 m, pow_le_one₀ (hrate j).1 (hrate j).2⟩
    have hon : Orthonormal ℝ (fun j : physPosIdx S hβ => physEigenvec S hβ j.val) :=
      (physTransferOpL2_spectral S hβ).2.2.2.2.1
    have hsum_w : Summable (fun j : physPosIdx S hβ => weight S hβ v j) :=
      summable_of_sum_le (fun j => sq_nonneg _) (fun s => by
        have hle := hon.sum_inner_products_le (s := s) v
        simpa only [weight, Real.norm_eq_abs, sq_abs] using hle)
    have hbessel' : ∑' j : physPosIdx S hβ, weight S hβ v j ≤ corr S E v 0 := by
      rw [corr_zero]
      exact hsum_w.tsum_le_of_sum_le fun s => by
        simpa only [weight, Real.norm_eq_abs, sq_abs] using hon.sum_inner_products_le (s := s) v
    have hsum_term : ∀ (k q : ℕ), Summable (fun j : physPosIdx S hβ =>
        weight S hβ v j * rm j ^ q * (1 - rm j) ^ k) := fun k q =>
      Summable.of_nonneg_of_le
        (fun j => mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hrm j).1 q))
          (pow_nonneg (sub_nonneg.mpr (hrm j).2) k))
        (fun j => by
          have h1 : rm j ^ q ≤ 1 := pow_le_one₀ (hrm j).1 (hrm j).2
          have h2 : (1 - rm j) ^ k ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr (hrm j).2) (by linarith [(hrm j).1])
          calc weight S hβ v j * rm j ^ q * (1 - rm j) ^ k
              ≤ weight S hβ v j * 1 * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h2
                  (pow_nonneg (sub_nonneg.mpr (hrm j).2) k)
                  (mul_nonneg (sq_nonneg _) zero_le_one)
            _ = weight S hβ v j := by ring)
        hsum_w
    have hcorr_succ_mul : ∀ n : ℕ,
        corr S E v ((n + 1) * m) = ∑' j : physPosIdx S hβ, weight S hβ v j * rm j ^ (n + 1) := by
      intro n
      have hidx : (n + 1) * m = (n * m + m') + 1 := by
        dsimp only [m]; ring
      rw [hidx, corr_succ_eq_spectral S hβ E v hv (n * m + m')]
      congr 1; funext j
      rw [← hidx, mul_comm (rate S hβ E j ^ ((n + 1) * m)), mul_comm (n + 1) m, pow_mul]
    have hsum_succ : ∀ (k n : ℕ),
        cmDiff k (fun i => corr S E v (i * m)) (n + 1) =
          ∑' j : physPosIdx S hβ, weight S hβ v j * rm j ^ (n + 1) * (1 - rm j) ^ k := by
      intro k
      induction k with
      | zero =>
        intro n
        rw [cmDiff_zero, hcorr_succ_mul n]
        congr 1; funext j; rw [pow_zero, mul_one]
      | succ k ih =>
        intro n
        rw [cmDiff_succ, ih n, ih (n + 1),
          ← (hsum_term k (n + 1)).tsum_sub (hsum_term k (n + 2))]
        congr 1; funext j
        rw [pow_succ (rm j) (n + 1), pow_succ (1 - rm j) k]
        ring
    have hcm_succ : ∀ k n : ℕ, 0 ≤ cmDiff k (fun i => corr S E v (i * m)) (n + 1) := by
      intro k n
      rw [hsum_succ k n]
      refine tsum_nonneg fun j =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (hrm j).1 _))
          (pow_nonneg (sub_nonneg.mpr (hrm j).2) _)
    have hsum_k : ∀ k : ℕ, Summable (fun j : physPosIdx S hβ =>
        weight S hβ v j * (1 - rm j) ^ k) := fun k => by
      simpa only [pow_zero, mul_one] using hsum_term k 0
    have h0_ge : ∀ k : ℕ,
        (∑' j : physPosIdx S hβ, weight S hβ v j * (1 - rm j) ^ k) ≤
          cmDiff k (fun i => corr S E v (i * m)) 0 := by
      intro k
      induction k with
      | zero =>
        simpa only [cmDiff_zero, Nat.zero_mul, pow_zero, mul_one] using hbessel'
      | succ k ih =>
        rw [cmDiff_succ, hsum_succ k 0]
        have hdiff : (∑' j : physPosIdx S hβ, weight S hβ v j * (1 - rm j) ^ (k + 1)) =
            (∑' j : physPosIdx S hβ, weight S hβ v j * (1 - rm j) ^ k) -
            (∑' j : physPosIdx S hβ, weight S hβ v j * rm j ^ 1 * (1 - rm j) ^ k) := by
          rw [← (hsum_k k).tsum_sub (hsum_term k 1)]
          congr 1; funext j; rw [pow_one, pow_succ]; ring
        rw [hdiff]
        linarith
    intro k n
    cases n with
    | zero =>
      refine le_trans ?_ (h0_ge k)
      refine tsum_nonneg fun j =>
        mul_nonneg (sq_nonneg _) (pow_nonneg (sub_nonneg.mpr (hrm j).2) k)
    | succ q => exact hcm_succ k q

/-- Subsampled shifted correlator `n ↦ 1 + corr S E v (n * m)` is completely monotone for every
stride `m : ℕ`. -/
theorem isCompletelyMonotone_one_add_corr_mul_step (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (v : physSubspace S)
    (hv : ⟪psi0Phys S E, v⟫ = 0) (m : ℕ) :
    IsCompletelyMonotone (fun n : ℕ => 1 + corr S E v (n * m)) :=
  isCompletelyMonotone_one_add (isCompletelyMonotone_corr_mul_step S hβ E v hv m)

/-! ## 2. Exact prepared-state correlator decomposition and floor-stride approximation -/

private theorem groundNormalizedWilsonTransfer_vac_fixed (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) :
    groundNormalizedWilsonTransfer S E (psi0Phys S E) = psi0Phys S E := by
  change E.r0⁻¹ • physTransferOpL2 S β (psi0Phys S E) = psi0Phys S E
  rw [physTransferOpL2_psi0Phys, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]

private theorem groundNormalizedWilsonTransfer_pow_vac (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (n : ℕ) :
    (groundNormalizedWilsonTransfer S E ^ n) (psi0Phys S E) = psi0Phys S E := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih, groundNormalizedWilsonTransfer_vac_fixed]

private theorem groundNormalizedWilsonTransfer_pow_apply_eq (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u : physSubspace S) (n : ℕ) :
    (groundNormalizedWilsonTransfer S E ^ n) u =
      (E.r0⁻¹ ^ n) • ((physTransferOpL2 S β ^ n) u) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih, map_smul]
    change E.r0⁻¹ ^ k • (E.r0⁻¹ • physTransferOpL2 S β ((physTransferOpL2 S β ^ k) u)) = _
    rw [smul_smul, mul_comm]

private theorem groundNormalizedWilsonTransfer_selfAdjoint' (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u w : physSubspace S) :
    ⟪groundNormalizedWilsonTransfer S E u, w⟫ = ⟪u, groundNormalizedWilsonTransfer S E w⟫ := by
  change ⟪E.r0⁻¹ • physTransferOpL2 S β u, w⟫ = ⟪u, E.r0⁻¹ • physTransferOpL2 S β w⟫
  simp only [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, real_inner_smul_right]
  congr 1
  exact transferOpL2_selfAdjoint S β u.1 w.1

private theorem groundNormalizedWilsonTransfer_pow_selfAdjoint (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u w : physSubspace S) (n : ℕ) :
    ⟪(groundNormalizedWilsonTransfer S E ^ n) u, w⟫ =
      ⟪u, (groundNormalizedWilsonTransfer S E ^ n) w⟫ := by
  induction n generalizing u w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      groundNormalizedWilsonTransfer_selfAdjoint', ih]
    congr 1
    -- Commutativity of `T` with `T^k`
    have hcomm : ∀ x, groundNormalizedWilsonTransfer S E ((groundNormalizedWilsonTransfer S E ^ k) x) =
        (groundNormalizedWilsonTransfer S E ^ k) (groundNormalizedWilsonTransfer S E x) := fun x => by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
        pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    exact (hcomm w).symm

/-- **Exact decomposition of the prepared-state Wilson Schwinger correlator:**
for any `u ⊥ psi0Phys S E`, with `ψ = u + psi0Phys S E` and
`T = groundNormalizedWilsonTransfer S E`:
  `⟪ψ, (T ^ n) ψ⟫ = 1 + corr S E u n` for all `n : ℕ`. -/
theorem inner_prepared_add_vac_eq (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β) (u : physSubspace S)
    (hu : ⟪psi0Phys S E, u⟫ = 0) (n : ℕ) :
    let T := groundNormalizedWilsonTransfer S E
    let ψ := u + psi0Phys S E
    ⟪ψ, (T ^ n) ψ⟫ = 1 + corr S E u n := by
  dsimp only
  set T := groundNormalizedWilsonTransfer S E
  set Ω := psi0Phys S E
  rw [map_add, groundNormalizedWilsonTransfer_pow_vac, inner_add_left, inner_add_right,
    inner_add_right]
  have hΩ_norm : ⟪Ω, Ω⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, psi0Phys_norm S E, one_pow]
  have huΩ : ⟪u, Ω⟫ = 0 := by rw [real_inner_comm]; exact hu
  have hΩTu : ⟪Ω, (T ^ n) u⟫ = 0 := by
    rw [← groundNormalizedWilsonTransfer_pow_selfAdjoint,
      groundNormalizedWilsonTransfer_pow_vac]
    exact hu
  have huTu : ⟪u, (T ^ n) u⟫ = corr S E u n := by
    rw [groundNormalizedWilsonTransfer_pow_apply_eq, Submodule.coe_inner, Submodule.coe_smul,
      real_inner_smul_right, ← Submodule.coe_inner]
    rfl
  rw [hΩ_norm, huΩ, hΩTu, huTu]
  ring

/-- Floor-stride approximation error: for any `n : ℕ`, `δ ≥ 0`, and `a > 0`,
`|n * ⌊δ / a⌋ - ⌊n * δ / a⌋| ≤ n + 1`. -/
theorem abs_nat_mul_floor_sub_floor_mul_le (n : ℕ) {δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a) :
    |((n * Nat.floor (δ / a) : ℕ) : ℝ) - (Nat.floor ((n : ℝ) * δ / a) : ℝ)| ≤
      (n : ℝ) + 1 := by
  have h1 : (Nat.floor (δ / a) : ℝ) ≤ δ / a := Nat.floor_le (div_nonneg hδ ha.le)
  have h2 : δ / a < (Nat.floor (δ / a) : ℝ) + 1 := Nat.lt_floor_add_one (δ / a)
  have h3 : (Nat.floor ((n : ℝ) * δ / a) : ℝ) ≤ (n : ℝ) * δ / a :=
    Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hδ) ha.le)
  have h4 : (n : ℝ) * δ / a < (Nat.floor ((n : ℝ) * δ / a) : ℝ) + 1 :=
    Nat.lt_floor_add_one ((n : ℝ) * δ / a)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hmul1 : (n : ℝ) * (Nat.floor (δ / a) : ℝ) ≤ (n : ℝ) * δ / a := by
    calc (n : ℝ) * (Nat.floor (δ / a) : ℝ)
        ≤ (n : ℝ) * (δ / a) := mul_le_mul_of_nonneg_left h1 hn0
      _ = (n : ℝ) * δ / a := by ring
  have hmul2 : (n : ℝ) * δ / a ≤ (n : ℝ) * ((Nat.floor (δ / a) : ℝ) + 1) := by
    calc (n : ℝ) * δ / a = (n : ℝ) * (δ / a) := by ring
      _ ≤ (n : ℝ) * ((Nat.floor (δ / a) : ℝ) + 1) := mul_le_mul_of_nonneg_left h2.le hn0
  rw [Nat.cast_mul, abs_le]
  constructor <;> linarith

/-- Exact excited spectral weight from `S_cont 0 = 2`, `vacMass ν = 1`, and spectral gap
`ν (Set.Ioo 0 M) = 0`: `ν (Set.Ici M) = 1` (and hence `0 < ν (Set.Ici M)`). -/
theorem spectral_measure_excited_weight_eq_one
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0)
    {M : ℝ} (hM : 0 < M)
    (h0 : laplaceCorr ν 0 = 2) (hVac : vacMass ν = 1)
    (hGap : ν (Set.Ioo 0 M) = 0) :
    ν (Set.Ici M) = 1 ∧ 0 < ν (Set.Ici M) := by
  have hIoi_sub : laplaceCorr ν 0 - vacMass ν =
      ∫ E in Set.Ioi (0 : ℝ), Real.exp (-0 * E) ∂ν :=
    laplaceCorr_sub_vacMass_eq_setIntegral_Ioi hsupp le_rfl
  have hIoi_toReal : (ν (Set.Ioi (0 : ℝ))).toReal = 1 := by
    have h1 : ∫ E in Set.Ioi (0 : ℝ), Real.exp (-0 * E) ∂ν = (ν (Set.Ioi (0 : ℝ))).toReal := by
      simp [Measure.real]
    linarith [hIoi_sub, h0, hVac, h1]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 M ∪ Set.Ici M := by
    ext E; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro hE
      by_cases hlt : E < M
      · exact Or.inl ⟨hE, hlt⟩
      · exact Or.inr (le_of_not_gt hlt)
    · rintro (⟨hE, _⟩ | hE)
      · exact hE
      · exact lt_of_lt_of_le hM hE
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) M) (Set.Ici M) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2 h1.2
  have hmeas_eq : ν (Set.Ioi (0 : ℝ)) = ν (Set.Ici M) := by
    rw [hsplit, measure_union hdisj measurableSet_Ici, hGap, zero_add]
  have hIci_toReal : (ν (Set.Ici M)).toReal = 1 := by rw [← hmeas_eq]; exact hIoi_toReal
  have hne_top : ν (Set.Ici M) ≠ ⊤ := measure_ne_top ν (Set.Ici M)
  have heq : ν (Set.Ici M) = 1 := by
    rw [← ENNReal.ofReal_toReal hne_top, hIci_toReal, ENNReal.ofReal_one]
  exact ⟨heq, by rw [heq]; exact zero_lt_one⟩

/-! ## 3. Full Continuum Bernstein–Widder + Complete Monotonicity + OS Hamiltonian Package -/

/-- **Full Continuum Bernstein–Widder, Complete Monotonicity, Positive Excited Spectral Weight,
and OS Hamiltonian Mass-Gap Package (zero additional hypotheses!):**
snaps `SU2ContinuumCrosswordBridge.groundedMassGap_expClustering_to_continuum_os_and_hamiltonian`
+ `normalizedWilsonPreparedState_bounds`
+ `isCompletelyMonotone_one_add_corr_mul_step`
+ `ContinuumBernsteinWidderSpectralBridge.continuum_cm_bernstein_and_mass_gap_bridge`
along `a_k = asymptoticSpacing (β k) → 0` with the EXACT same hypotheses as
`groundedMassGap_expClustering_to_continuum_os_and_hamiltonian`. -/
theorem groundedMassGap_expClustering_to_full_continuum_bernstein_os_package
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
        Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      S_cont 0 = 2 ∧
      (∀ t : ℝ, 0 ≤ t → 1 ≤ S_cont t ∧ 0 < S_cont t) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-M * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 / 4 : ℝ) ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ {Ω_cont}) ∧
      -- Continuum complete monotonicity at EVERY physical time step `δ > 0` (and on `ℕ`)
      (∀ δ : ℝ, 0 < δ → IsCompletelyMonotone (fun n : ℕ => S_cont ((n : ℝ) * δ))) ∧
      IsCompletelyMonotone (fun n : ℕ => S_cont (n : ℝ)) ∧
      -- Bernstein–Widder weak moment convergence on `ℕ`
      (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure (fun n => S_cont (n : ℝ)) N))
        atTop (𝓝 (S_cont (m : ℝ)))) ∧
      -- Spectral-measure uniqueness from integer moments
      (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
        ν₁ (Set.Iio 0) = 0 → ν₂ (Set.Iio 0) = 0 →
        (∀ n : ℕ, S_cont (n : ℝ) = laplaceCorr ν₁ (n : ℝ)) →
        (∀ n : ℕ, S_cont (n : ℝ) = laplaceCorr ν₂ (n : ℝ)) →
        (∀ (f : ℝ → ℝ), Measurable f → ContinuousOn f (Set.Icc (0 : ℝ) 1) →
          ∫ E, f (Real.exp (-E)) ∂ν₁ = ∫ E, f (Real.exp (-E)) ∂ν₂) ∧
        (∀ t : ℝ, 0 ≤ t → laplaceCorr ν₁ t = laplaceCorr ν₂ t)) ∧
      -- Spectral gap, EXACT excited spectral weight `ν (Ici M) = 1 > 0`, OS semigroup & Hamiltonian gap
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ n : ℕ, S_cont (n : ℝ) = laplaceCorr ν (n : ℝ)) →
        vacMass ν = 1 →
        ν (Set.Ioo 0 M) = 0 ∧
        ν (Set.Ici M) = 1 ∧
        0 < ν (Set.Ici M) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f)) := by
  dsimp only
  set a : ℕ → ℝ := fun k => asymptoticSpacing (β k)
  set S : ℕ → SpatialSlice := fun k => spatialTorus3D (L k)
  set E : ∀ k, PrincipalEigenpair (S k) (β k) :=
    fun k => canonicalPrincipalEigenpair (S k) (β k)
  set v : ∀ k, physSubspace (S k) := fun k => blockAvgPlaqVec (S k) (E k) (B k)
  set T : ∀ k, physSubspace (S k) →L[ℝ] physSubspace (S k) :=
    fun k => groundNormalizedWilsonTransfer (S k) (E k)
  set u : ∀ k, physSubspace (S k) :=
    fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ
  set ψ : ∀ k, physSubspace (S k) := fun k => u k + psi0Phys (S k) (E k)
  set S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
  obtain ⟨M, φ, S_cont, hRP, hM, hφ_mono, hSurv, hConv, hDec, hExc, hNotOne, _⟩ :=
    groundedMassGap_expClustering_to_continuum_os_and_hamiltonian
      hPMG L hβ hβ_top ha_zero hL3 hL_phys d B hBne hB hChi hσ hb hK hμ hC hJoint
  -- Prepared-state bounds along EVERY index `φ k` (discharged directly from `hSurv`!)
  set ρ : ℝ := Real.exp (-2 * (2 * K) * (σ + b))
  have hρ_pos : 0 < ρ := Real.exp_pos _
  set E_max : ℝ := 1 / (σ * Real.sqrt ρ)
  have hE_max_nonneg : 0 ≤ E_max := by positivity
  have hPrep : ∀ k,
      ‖u (φ k)‖ = 1 ∧ ⟪psi0Phys (S (φ k)) (E (φ k)), u (φ k)⟫ = 0 ∧
      ‖u (φ k) - T (φ k) (u (φ k))‖ ≤ E_max * a (φ k) := by
    intro k
    set j := φ k
    have hv_orth : ⟪psi0Phys (S j) (E j), v j⟫ = 0 :=
      blockAvgPlaqVec_orth (S j) (E j) (B j)
    have hv_ne : v j ≠ 0 := by
      have hchi_pos := hChi j
      unfold blockPlaqSusceptibility at hchi_pos
      have hnorm_pos : 0 < ‖v j‖ ^ 2 := by
        have hcard_pos : (0 : ℝ) < ((B j).card : ℝ) := Nat.cast_pos.mpr (hBne j)
        nlinarith
      intro h0
      rw [h0, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hnorm_pos
      exact lt_irrefl 0 hnorm_pos
    have hKeep : ρ * ‖v j‖ ^ 2 ≤
        ‖(T j ^ (Nat.floor (σ / a j) + 1)) (v j)‖ ^ 2 := by
      have hs := hSurv k
      dsimp only at hs
      rw [corr_zero] at hs
      have hcorr_nn : corr (S j) (E j) (v j)
            ((Nat.floor (σ / a j) + 1) + (Nat.floor (σ / a j) + 1)) =
          ‖(T j ^ (Nat.floor (σ / a j) + 1)) (v j)‖ ^ 2 := by
        set n := Nat.floor (σ / a j) + 1
        have h1 : corr (S j) (E j) (v j) (n + n) = ⟪v j, (T j ^ (n + n)) (v j)⟫ := by
          rw [groundNormalizedWilsonTransfer_pow_apply_eq, Submodule.coe_inner, Submodule.coe_smul,
            real_inner_smul_right, ← Submodule.coe_inner]; rfl
        rw [h1, pow_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ← groundNormalizedWilsonTransfer_pow_selfAdjoint, real_inner_self_eq_norm_sq]
      rwa [← hcorr_nn]
    exact normalizedWilsonPreparedState_bounds (S j) (hβ j).le (E j) (v j) hv_orth hv_ne
      (asymptoticSpacing_pos (hβ j)) hσ hρ_pos hKeep
  -- Exact decomposition `S_lat (φ k) n = 1 + corr (S (φ k)) (E (φ k)) (u (φ k)) n`
  have hS_lat_eq : ∀ k n, S_lat (φ k) n = 1 + corr (S (φ k)) (E (φ k)) (u (φ k)) n := fun k n =>
    inner_prepared_add_vac_eq (S (φ k)) (E (φ k)) (u (φ k)) (hPrep k).2.1 n
  -- `S_cont 0 = 2`
  have hConv' : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (𝓝 (S_cont t)) := hConv
  have hZero : S_cont 0 = 2 := by
    have hlim0 := hConv' 0 le_rfl
    have hconst : (fun k => S_phys a S_lat (φ k) 0) = fun _ => (2 : ℝ) := by
      funext k
      unfold S_phys
      rw [zero_div, Nat.floor_zero, hS_lat_eq k 0, corr_zero, (hPrep k).1]
      norm_num
    rw [hconst] at hlim0
    exact tendsto_nhds_unique hlim0 tendsto_const_nhds
  -- `1 ≤ S_cont t` and `0 < S_cont t` for all `t ≥ 0`
  have hPos : ∀ t : ℝ, 0 ≤ t → 1 ≤ S_cont t ∧ 0 < S_cont t := by
    intro t ht
    have hge1 : 1 ≤ S_cont t := by
      refine ge_of_tendsto' (hConv' t ht) fun k => ?_
      unfold S_phys
      rw [hS_lat_eq k (Nat.floor (t / a (φ k)))]
      have hnn := corr_nonneg (S (φ k)) (hβ (φ k)).le (E (φ k)) (u (φ k)) (hPrep k).2.1
        (Nat.floor (t / a (φ k)))
      linarith
    exact ⟨hge1, by linarith⟩
  -- Continuum complete monotonicity at EVERY physical step `δ > 0`
  have ha_sub_zero : Tendsto (fun k => a (φ k)) atTop (𝓝 0) :=
    ha_zero.comp hφ_mono.tendsto_atTop
  have hCM_all : ∀ δ : ℝ, 0 < δ → IsCompletelyMonotone (fun n : ℕ => S_cont ((n : ℝ) * δ)) := by
    intro δ hδ
    let seq : ℕ → ℕ → ℝ := fun k n => S_lat (φ k) (n * Nat.floor (δ / a (φ k)))
    have hcm_seq : ∀ k, IsCompletelyMonotone (seq k) := by
      intro k
      have heq : seq k = fun n => 1 + corr (S (φ k)) (E (φ k)) (u (φ k))
          (n * Nat.floor (δ / a (φ k))) := by
        funext n; exact hS_lat_eq k _
      rw [heq]
      exact isCompletelyMonotone_one_add_corr_mul_step (S (φ k)) (hβ (φ k)).le (E (φ k))
        (u (φ k)) (hPrep k).2.1 (Nat.floor (δ / a (φ k)))
    have hlim_seq : ∀ n : ℕ, Tendsto (fun k => seq k n) atTop (𝓝 (S_cont ((n : ℝ) * δ))) := by
      intro n
      have hconv_n := hConv' ((n : ℝ) * δ) (mul_nonneg (Nat.cast_nonneg n) hδ.le)
      have hdiff_zero : Tendsto
          (fun k => seq k n - S_phys a S_lat (φ k) ((n : ℝ) * δ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun k => 2 * E_max * ((n : ℝ) + 1) * a (φ k))
          (Eventually.of_forall fun k => ?_) ?_
        · show |S_lat (φ k) (n * Nat.floor (δ / a (φ k))) -
              S_lat (φ k) (Nat.floor ((n : ℝ) * δ / a (φ k)))| ≤
            2 * E_max * ((n : ℝ) + 1) * a (φ k)
          have hContr : ∀ x, ‖T (φ k) x‖ ≤ ‖x‖ :=
            groundNormalizedWilsonTransfer_norm_le (S (φ k)) (hβ (φ k)).le (E (φ k))
          have hLip := transfer_correlator_lipschitz_of_energy_bound hContr (ψ (φ k))
            (n * Nat.floor (δ / a (φ k))) (Nat.floor ((n : ℝ) * δ / a (φ k)))
          have hψ_norm : ‖ψ (φ k)‖ ≤ 2 := by
            calc ‖u (φ k) + psi0Phys (S (φ k)) (E (φ k))‖
                ≤ ‖u (φ k)‖ + ‖psi0Phys (S (φ k)) (E (φ k))‖ := norm_add_le _ _
              _ = 2 := by rw [(hPrep k).1, psi0Phys_norm]; norm_num
          have hψ_energy : ‖ψ (φ k) - T (φ k) (ψ (φ k))‖ ≤ E_max * a (φ k) := by
            have hsub : ψ (φ k) - T (φ k) (ψ (φ k)) = u (φ k) - T (φ k) (u (φ k)) := by
              change (u (φ k) + psi0Phys (S (φ k)) (E (φ k))) -
                T (φ k) (u (φ k) + psi0Phys (S (φ k)) (E (φ k))) = _
              rw [map_add, groundNormalizedWilsonTransfer_vac_fixed]
              abel
            rw [hsub]
            exact (hPrep k).2.2
          have hfloor := abs_nat_mul_floor_sub_floor_mul_le n hδ.le
            (asymptoticSpacing_pos (hβ (φ k)))
          have hprod : ‖ψ (φ k)‖ * ‖ψ (φ k) - T (φ k) (ψ (φ k))‖ ≤ 2 * (E_max * a (φ k)) :=
            mul_le_mul hψ_norm hψ_energy (norm_nonneg _) (by norm_num)
          have hstep := mul_le_mul hprod hfloor (abs_nonneg _)
            (mul_nonneg (by norm_num) (mul_nonneg hE_max_nonneg (asymptoticSpacing_pos (hβ (φ k))).le))
          calc |S_lat (φ k) (n * Nat.floor (δ / a (φ k))) -
                S_lat (φ k) (Nat.floor ((n : ℝ) * δ / a (φ k)))|
              ≤ ‖ψ (φ k)‖ * ‖ψ (φ k) - T (φ k) (ψ (φ k))‖ *
                |((n * Nat.floor (δ / a (φ k)) : ℕ) : ℝ) -
                  (Nat.floor ((n : ℝ) * δ / a (φ k)) : ℝ)| := hLip
            _ ≤ 2 * (E_max * a (φ k)) * ((n : ℝ) + 1) := hstep
            _ = 2 * E_max * ((n : ℝ) + 1) * a (φ k) := by ring
        · simpa only [mul_zero] using ha_sub_zero.const_mul (2 * E_max * ((n : ℝ) + 1))
      have hadd := hdiff_zero.add hconv_n
      simpa only [zero_add, sub_add_cancel] using hadd
    exact isCompletelyMonotone_of_tendsto hcm_seq hlim_seq
  have hCM_nat : IsCompletelyMonotone (fun n : ℕ => S_cont (n : ℝ)) := by
    simpa only [mul_one] using hCM_all 1 zero_lt_one
  -- Snap into `ContinuumBernsteinWidderSpectralBridge.continuum_cm_bernstein_and_mass_gap_bridge`
  have hBW := continuum_cm_bernstein_and_mass_gap_bridge
    (fun n : ℕ => S_cont (n : ℝ)) 1 4 M hCM_nat hM (fun n => by
      have hd := hDec (n : ℝ) (Nat.cast_nonneg n)
      simpa only [one_pow] using (le_abs_self (S_cont (n : ℝ) - 1)).trans hd)
  refine ⟨M, φ, S_cont, hRP, hM, hφ_mono, hSurv, hConv, hZero, hPos, hDec, hExc, hNotOne,
    hCM_all, hCM_nat, hBW.1, hBW.2.1, ?_⟩
  intro ν _ hsupp hRep hVac
  have hSpec := hBW.2.2 ν hsupp hRep (by rw [hVac, one_pow])
  have h0_nu : laplaceCorr ν 0 = 2 := by
    have h0 := hRep 0
    simp only [Nat.cast_zero] at h0
    linarith [hZero, h0]
  have hExcWt := spectral_measure_excited_weight_eq_one hsupp hM h0_nu hVac hSpec.1
  exact ⟨hSpec.1, hExcWt.1, hExcWt.2, hSpec.2.1, hSpec.2.2⟩

#print axioms isCompletelyMonotone_corr_mul_step
#print axioms inner_prepared_add_vac_eq
#print axioms spectral_measure_excited_weight_eq_one
#print axioms groundedMassGap_expClustering_to_full_continuum_bernstein_os_package

end MathIR.YM.SU2ContinuumFullBernsteinOSBridge
