import MathIR.YM.SU2StrongCouplingFullOSPackage

/-!
  MathIR/YM/SU2BlockAvgPositiveLagAndBernsteinBridge.lean
  -------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Crossword Round 3 **all-`β > 0` volume-uniform positive-lag survival & Bernstein–Widder
  complete-monotonicity spectral-gap package for 3D block-averaged and APE-smeared observables**:

  1. **All-`β > 0` Block-Averaged Plaquette Positive-Lag Survival (`blockAvgPlaq_readout_all_beta`,
     `blockAvgPlaq_lag1_survival_of_var`, `blockAvgPlaq_allLag_survival_of_var`,
     `blockAvgPlaq_allLag_survival_of_susceptibility`):**
     Averages `SU2StrongCouplingFullOSPackage.plaquette_readout_all_beta` over `p ∈ B` (where
     the `|B|` factor cancels identically!) to prove unconditionally for **every** `SpatialSlice S`,
     **every** `β > 0`, **every** `E : PrincipalEigenpair S β`, **every** nonempty finite block
     `B : Finset S.Plaq` (including `fixedOrientCubeBlock L R d x₀`), and **every** lag `n : ℕ`:
     - For any variance floor `0 < c_var ≤ ‖blockAvgPlaqVec S E B‖ ^ 2`:
       `0 < thresholdPos (min β 1) (Real.sqrt c_var / 128) ^ n * c_var
          ≤ corr S E (blockAvgPlaqVec S E B) n`
       — completely volume-uniform and valid for **all `β > 0`** (not just strong coupling!).
     - Equivalently, in terms of Wave 3's block susceptibility `χ_B = |B| * Var(O_B)`, for any
       susceptibility floor `0 < c_chi ≤ blockPlaqSusceptibility S E B`:
       `thresholdPos (min β 1) (Real.sqrt (c_chi / |B|) / 128) ^ n * (c_chi / |B|)
          ≤ corr S E (blockAvgPlaqVec S E B) n`.

  2. **All-`β ≥ 0` Complete Monotonicity for Block-Averaged & Smeared Observables
     (`isCompletelyMonotone_blockAvgPlaq`, `isCompletelyMonotone_smearedSinglePlaq`):**
     For every `SpatialSlice S`, `0 ≤ β`, `E : PrincipalEigenpair S β`, every block `B`, and
     every APE smearing depth `n : ℕ`:
     - `IsCompletelyMonotone (corr S E (blockAvgPlaqVec S E B))`
     - `IsCompletelyMonotone (corr S E (smearedSinglePlaqVec S E α n p))`.

  3. **Subsequential Block-Averaged Bernstein–Widder + Hamiltonian Form Mass Gap Package
     (`blockAvgPlaq_subseq_bernstein_and_hamiltonian_gap`):**
     Snaps any sequence of finite-volume block-averaged plaquette correlators with a uniform
     variance floor `0 < c_var ≤ ‖v k‖²` and uniform exponential decay `≤ A * exp (-M * t)`
     (at fixed `β > 0`) into `ContinuumBernsteinWidderSpectralBridge.continuum_cm_bernstein_and_mass_gap_bridge`,
     yielding:
     - Subsequential limit `S_full_cont : ℕ → ℝ` of `1 + corr (S k) (E k) (v k) t`,
     - **Strict all-lag positive survival** `0 < thresholdPos (min β 1) (√c_var / 128) ^ t * c_var ≤ S_full_cont t - 1`
       for every `t : ℕ` (ruling out `T|_{Ω⊥} = 0` on the block-averaged sector!),
     - **Complete monotonicity + Bernstein–Widder weak moment convergence + spectral-measure uniqueness**,
     - **Spectral gap `ν (Ioo 0 M) = 0`, strictly positive excited spectral weight `0 < ν (Ici M)`,
       OS semigroup contraction, and Hamiltonian form gap `M * ‖f‖² ≤ osHamiltonianForm ν f`**.

  `what_it_does_not_establish`:
  - `blockAvgPlaq_allLag_survival_of_var` and `blockAvgPlaq_subseq_bernstein_and_hamiltonian_gap`
    take the block variance floor `c_var ≤ ‖blockAvgPlaqVec S E B‖²` (and exponential decay
    rate `M > 0`) as explicit inputs; proving `c_var` / block-susceptibility growth and `M > 0`
    at weak coupling `β → ∞` remains open.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory Set
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2WilsonKLSusceptibility
  (centeredMark centeredMark_orth corr corr_zero corr_pow_lower_of_first_ratio)
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonPlaquetteVarianceFloor
open MathIR.YM.SU2WilsonBlockAvgDirichlet
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.ContinuumOSHamiltonianAndSpectralGap
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open MathIR.YM.SU2StrongCouplingFullOSPackage

namespace MathIR.YM.SU2BlockAvgPositiveLagAndBernsteinBridge

/-! ## 1. All-`β > 0` volume-uniform positive-lag survival for block-averaged plaquettes -/

/-- **All-`β > 0` block-averaged plaquette readout bound (the `|B|` factor cancels identically):**
for ANY `SpatialSlice S`, ANY `β > 0`, ANY `E : PrincipalEigenpair S β`, ANY nonempty block
`B : Finset S.Plaq`, ANY `s ∈ (0, 1]`, and ANY unit vector `f` with
`qPos E f ≤ thresholdPos (min β 1) s`:
  `|l2Inner (sliceHaar S) f (mulObs S (blockAvgPlaqObs S B) E.ψ0)| ≤ 64 * s`. -/
theorem blockAvgPlaq_readout_all_beta (S : SpatialSlice) {β : ℝ} (hβ : 0 < β)
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) (hB : 0 < B.card)
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (f : BoundedMeasurableObs (SpatialConfig S))
    (hf : l2Inner (sliceHaar S) f f ≤ 1)
    (hq : qPos E f ≤ thresholdPos (min β 1) s) :
    |l2Inner (sliceHaar S) f (mulObs S (blockAvgPlaqObs S B) E.ψ0)| ≤ 64 * s := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  -- Express `l2Inner f (mulObs (blockAvgPlaqObs B) E.ψ0)` as the average over `p ∈ B`
  have havg : l2Inner (sliceHaar S) f (mulObs S (blockAvgPlaqObs S B) E.ψ0) =
      (B.card : ℝ)⁻¹ * ∑ p ∈ B,
        l2Inner (sliceHaar S) f (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0) := by
    have hInt : ∀ p ∈ B, Integrable (fun U : SpatialConfig S =>
        f U * mulObs S (bareSpatialPlaquetteObs S p) E.ψ0 U) (sliceHaar S) := fun p _ =>
      (f * mulObs S (bareSpatialPlaquetteObs S p) E.ψ0).integrable (sliceHaar S)
    unfold l2Inner
    rw [← integral_finsetSum B hInt, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => ?_)
    change f U * (((B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U p)) * E.ψ0 U) =
      (B.card : ℝ)⁻¹ * ∑ p ∈ B, f U * (halfReTr (plaqHolonomy S U p) * E.ψ0 U)
    have h1 : ∑ p ∈ B, f U * (halfReTr (plaqHolonomy S U p) * E.ψ0 U) =
        f U * ((∑ p ∈ B, halfReTr (plaqHolonomy S U p)) * E.ψ0 U) := by
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [h1]; ring
  rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hcard)]
  calc (B.card : ℝ)⁻¹ *
        |∑ p ∈ B, l2Inner (sliceHaar S) f (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0)|
      ≤ (B.card : ℝ)⁻¹ *
          ∑ p ∈ B, |l2Inner (sliceHaar S) f (mulObs S (bareSpatialPlaquetteObs S p) E.ψ0)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (B.card : ℝ)⁻¹ * ∑ _p ∈ B, (64 * s) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun p _ => plaquette_readout_all_beta E hβ hs f hf hq p)
          (inv_nonneg.mpr hcard.le)
    _ = 64 * s := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- Explicit, volume-uniform lag-1 survival rate for a block-averaged plaquette observable
given a variance floor `c_var > 0`. -/
def blockAvgLagRate (β c_var : ℝ) : ℝ :=
  thresholdPos (min β 1) (Real.sqrt c_var / 128)

theorem blockAvgLagRate_pos {β c_var : ℝ} (hβ : 0 < β) (hc : 0 < c_var) :
    0 < blockAvgLagRate β c_var := by
  unfold blockAvgLagRate
  exact thresholdPos_pos (lt_min hβ zero_lt_one) (div_pos (Real.sqrt_pos.mpr hc) (by norm_num))

/-- **All-`β > 0` volume-uniform lag-1 survival lower bound for ANY nonempty block `B`:**
for EVERY `SpatialSlice S`, EVERY `β > 0`, EVERY `E : PrincipalEigenpair S β`, and EVERY
nonempty `B : Finset S.Plaq` with variance floor `0 < c_var ≤ ‖blockAvgPlaqVec S E B‖²`:
  `blockAvgLagRate β c_var * corr S E (blockAvgPlaqVec S E B) 0
     ≤ corr S E (blockAvgPlaqVec S E B) 1`. -/
theorem blockAvgPlaq_lag1_survival_of_var (S : SpatialSlice) {β c_var : ℝ}
    (hβ : 0 < β) (hc : 0 < c_var)
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) (hB : 0 < B.card)
    (hVar : c_var ≤ ‖blockAvgPlaqVec S E B‖ ^ 2) :
    blockAvgLagRate β c_var * corr S E (blockAvgPlaqVec S E B) 0 ≤
      corr S E (blockAvgPlaqVec S E B) 1 := by
  let u := blockAvgPlaqVec S E B
  have hu_pos : 0 < ‖u‖ := by
    have hsq : 0 < ‖u‖ ^ 2 := lt_of_lt_of_le hc hVar
    by_contra h
    push Not at h
    have hz : ‖u‖ = 0 := le_antisymm h (norm_nonneg u)
    rw [hz] at hsq
    norm_num at hsq
  have hu_ge : Real.sqrt c_var ≤ ‖u‖ := by
    have hsq : (Real.sqrt c_var) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [Real.sq_sqrt hc.le]; exact hVar
    exact le_of_sq_le_sq hsq hu_pos.le
  -- Also `‖u‖ ^ 2 ≤ 1` since `|blockAvgPlaqObs S B U| ≤ 1`
  have hu_le_one : ‖u‖ ^ 2 ≤ 1 := by
    change ‖blockAvgPlaqVec S E B‖ ^ 2 ≤ 1
    unfold blockAvgPlaqVec
    rw [centeredMark_norm_sq_eq_groundState_variance]
    let fObs := blockAvgPlaqObs S B
    have hbd : ∀ U, |fObs U| ≤ 1 := by
      intro U
      have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
      change |(B.card : ℝ)⁻¹ * ∑ p ∈ B, halfReTr (plaqHolonomy S U p)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcard)]
      calc (B.card : ℝ)⁻¹ * |∑ p ∈ B, halfReTr (plaqHolonomy S U p)|
          ≤ (B.card : ℝ)⁻¹ * ∑ p ∈ B, |halfReTr (plaqHolonomy S U p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
        _ ≤ (B.card : ℝ)⁻¹ * ∑ _p ∈ B, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun p _ => abs_le.mpr (halfReTr_mem_Icc _))
              (inv_nonneg.mpr hcard.le)
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard.ne']
    refine (ProbabilityTheory.variance_le_expectation_sq fObs.measurable'.aestronglyMeasurable).trans ?_
    calc ∫ U, (fObs U) ^ 2 ∂(groundStateMeasure E)
        ≤ ∫ _U, (1 : ℝ) ∂(groundStateMeasure E) := by
          refine integral_mono ?_ (integrable_const 1) fun U => ?_
          · refine Integrable.of_bound (fObs.measurable'.pow_const 2).aestronglyMeasurable 1
              (Eventually.of_forall fun U' => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            nlinarith [hbd U', abs_nonneg (fObs U')]
          · rw [← sq_abs]; nlinarith [hbd U, abs_nonneg (fObs U)]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hc_le_one : c_var ≤ 1 := hVar.trans hu_le_one
  let fObs := blockAvgPlaqObs S B
  let c := ⟪psi0Phys S E, sliceMulPhysOp S fObs (blockAvgPlaqObs_gaugeInvariant S B) (psi0Phys S E)⟫
  let g_u : BoundedMeasurableObs (SpatialConfig S) := mulObs S fObs E.ψ0 - c • E.ψ0
  have hu_eq : (u : Lp ℝ 2 (sliceHaar S)) = obsToL2 S g_u := by
    change sliceMulOpL2 S fObs (obsToL2 S E.ψ0) - c • obsToL2 S E.ψ0 = obsToL2 S g_u
    rw [sliceMulOpL2_obsToL2]
    apply Lp.ext
    filter_upwards [obsToL2_coeFn_ae S g_u, obsToL2_coeFn_ae S (mulObs S fObs E.ψ0),
      obsToL2_coeFn_ae S E.ψ0,
      Lp.coeFn_sub (obsToL2 S (mulObs S fObs E.ψ0)) (c • obsToL2 S E.ψ0),
      Lp.coeFn_smul c (obsToL2 S E.ψ0)] with U h1 h2 h3 h4 h5
    rw [h4, Pi.sub_apply, h2, h5, Pi.smul_apply, h3, h1]
    rfl
  let f_unit : BoundedMeasurableObs (SpatialConfig S) := ‖u‖⁻¹ • g_u
  have hunit_ip : l2Inner (sliceHaar S) f_unit f_unit ≤ 1 := by
    have hnorm : l2Inner (sliceHaar S) g_u g_u = ‖u‖ ^ 2 := by
      rw [← obsToL2_inner, ← hu_eq, real_inner_self_eq_norm_sq]; rfl
    unfold f_unit
    rw [l2Inner_smul_left, l2Inner_smul_right, hnorm]
    have h1 : ‖u‖⁻¹ * (‖u‖⁻¹ * ‖u‖ ^ 2) = 1 := by field_simp [hu_pos.ne']
    rw [h1]
  have hread_eq : l2Inner (sliceHaar S) f_unit (mulObs S fObs E.ψ0) = ‖u‖ := by
    have horth : l2Inner (sliceHaar S) g_u E.ψ0 = 0 := by
      rw [← obsToL2_inner, ← hu_eq, real_inner_comm]
      exact blockAvgPlaqVec_orth S E B
    have hgu_self : l2Inner (sliceHaar S) g_u (mulObs S fObs E.ψ0) = ‖u‖ ^ 2 := by
      have hsub : mulObs S fObs E.ψ0 = g_u + c • E.ψ0 := by
        ext U; change fObs U * E.ψ0 U = (fObs U * E.ψ0 U - c * E.ψ0 U) + c * E.ψ0 U; ring
      rw [hsub, l2Inner_add_right, l2Inner_smul_right, horth, mul_zero, add_zero,
        ← obsToL2_inner, ← hu_eq, real_inner_self_eq_norm_sq]
      rfl
    unfold f_unit
    rw [l2Inner_smul_left, hgu_self]
    field_simp [hu_pos.ne']
  have hq_eq : qPos E f_unit = corr S E u 1 / ‖u‖ ^ 2 := by
    unfold qPos f_unit
    rw [map_smul, l2Inner_smul_left, l2Inner_smul_right]
    have hT : l2Inner (sliceHaar S) g_u (transferOpNorm E g_u) = corr S E u 1 := by
      unfold corr
      rw [pow_one, pow_one, Submodule.coe_inner]
      change l2Inner (sliceHaar S) g_u (E.r0⁻¹ • transferOp S β g_u) =
        E.r0⁻¹ * ⟪(u : Lp ℝ 2 (sliceHaar S)), transferOpL2 S β (u : Lp ℝ 2 (sliceHaar S))⟫
      rw [l2Inner_smul_right, hu_eq, transferOpL2_obsToL2, obsToL2_inner]
    rw [hT]
    field_simp [hu_pos.ne']
  rw [corr_zero]
  by_contra hlt
  push Not at hlt
  have hq_le : qPos E f_unit ≤ blockAvgLagRate β c_var := by
    rw [hq_eq, div_le_iff₀ (pow_pos hu_pos 2)]
    exact hlt.le
  let s := Real.sqrt c_var / 128
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hc) (by norm_num)
  have hs_le_one : s ≤ 1 := by
    have hsq1 : Real.sqrt c_var ≤ 1 := Real.sqrt_le_one.mpr hc_le_one
    dsimp only [s]; linarith
  have hbd := blockAvgPlaq_readout_all_beta S hβ E B hB ⟨hs_pos, hs_le_one⟩ f_unit hunit_ip hq_le
  rw [hread_eq, abs_of_pos hu_pos] at hbd
  have h64 : 64 * s = Real.sqrt c_var / 2 := by dsimp only [s]; ring
  rw [h64] at hbd
  linarith [Real.sqrt_pos.mpr hc]

/-- **All-`β > 0` volume-uniform all-lag positive survival for ANY nonempty block `B`:**
  `blockAvgLagRate β c_var ^ n * c_var ≤ corr S E (blockAvgPlaqVec S E B) n` for EVERY `n : ℕ`. -/
theorem blockAvgPlaq_allLag_survival_of_var (S : SpatialSlice) {β c_var : ℝ}
    (hβ : 0 < β) (hc : 0 < c_var)
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) (hB : 0 < B.card)
    (hVar : c_var ≤ ‖blockAvgPlaqVec S E B‖ ^ 2) (n : ℕ) :
    blockAvgLagRate β c_var ^ n * c_var ≤ corr S E (blockAvgPlaqVec S E B) n := by
  let u := blockAvgPlaqVec S E B
  have h0 : c_var ≤ corr S E u 0 := by rw [corr_zero]; exact hVar
  cases n with
  | zero => simpa only [pow_zero, one_mul] using h0
  | succ m =>
    have hlag1 := blockAvgPlaq_lag1_survival_of_var S hβ hc E B hB hVar
    have hpow := corr_pow_lower_of_first_ratio (S := S) (hβ := hβ.le) (E := E) (v := u)
      (blockAvgPlaqVec_orth S E B) m (blockAvgLagRate_pos hβ hc) hlag1
    exact (mul_le_mul_of_nonneg_left h0
      (pow_nonneg (blockAvgLagRate_pos hβ hc).le (m + 1))).trans hpow

/-- **Susceptibility-parameterized all-`β > 0` all-lag positive survival:**
given any block susceptibility floor `0 < c_chi ≤ blockPlaqSusceptibility S E B`,
  `blockAvgLagRate β (c_chi / |B|) ^ n * (c_chi / |B|) ≤ corr S E (blockAvgPlaqVec S E B) n`. -/
theorem blockAvgPlaq_allLag_survival_of_susceptibility (S : SpatialSlice) {β c_chi : ℝ}
    (hβ : 0 < β) (hchi_pos : 0 < c_chi)
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) (hB : 0 < B.card)
    (hChi : c_chi ≤ blockPlaqSusceptibility S E B) (n : ℕ) :
    blockAvgLagRate β (c_chi / (B.card : ℝ)) ^ n * (c_chi / (B.card : ℝ)) ≤
      corr S E (blockAvgPlaqVec S E B) n := by
  have hcard : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB
  have hc_var : 0 < c_chi / (B.card : ℝ) := div_pos hchi_pos hcard
  have hVar : c_chi / (B.card : ℝ) ≤ ‖blockAvgPlaqVec S E B‖ ^ 2 := by
    rw [div_le_iff₀ hcard]
    unfold blockPlaqSusceptibility at hChi
    linarith
  exact blockAvgPlaq_allLag_survival_of_var S hβ hc_var E B hB hVar n

/-! ## 2. All-`β ≥ 0` complete monotonicity for block-averaged & smeared observables -/

theorem isCompletelyMonotone_blockAvgPlaq (S : SpatialSlice) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (B : Finset S.Plaq) :
    IsCompletelyMonotone (corr S E (blockAvgPlaqVec S E B)) :=
  isCompletelyMonotone_corr S hβ E (blockAvgPlaqVec S E B) (blockAvgPlaqVec_orth S E B)

theorem isCompletelyMonotone_smearedSinglePlaq (S : SpatialSlice) {β α : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair S β) (n : ℕ) (p : S.Plaq) :
    IsCompletelyMonotone (corr S E (smearedSinglePlaqVec S E α n p)) :=
  isCompletelyMonotone_corr S hβ E (smearedSinglePlaqVec S E α n p)
    (smearedSinglePlaqVec_orth S E α n p)

/-! ## 3. Subsequential block-averaged Bernstein–Widder & Hamiltonian mass-gap package -/

/-- **All-`β > 0` Subsequential Block-Averaged Positive-Lag + Bernstein–Widder + Hamiltonian
Mass-Gap Package:**
for ANY sequence of spatial slices `S k` at fixed `β > 0` with nonempty blocks `B k`,
a uniform variance floor `0 < c_var ≤ ‖blockAvgPlaqVec (S k) (E k) (B k)‖²`, and uniform
exponential decay `corr (S k) (E k) (v k) t ≤ A * exp (-M * t)` (`M > 0`), extracts a
subsequential limit `S_full_cont` of `1 + corr (S k) (E k) (v k) t` satisfying:
1. Exponential decay `|S_full_cont t - 1| ≤ A * exp (-M * t)`,
2. **Strict all-lag positive survival** `0 < blockAvgLagRate β c_var ^ t * c_var ≤ S_full_cont t - 1`
   for EVERY `t : ℕ`,
3. **Complete monotonicity** `IsCompletelyMonotone S_full_cont`,
4. **Bernstein–Widder weak moment convergence & spectral-measure uniqueness**,
5. For ANY finite Borel spectral measure `ν` on `[0, ∞)` representing `S_full_cont` with `vacMass ν = 1`:
   `ν (Set.Ioo 0 M) = 0`, `0 < ν (Set.Ici M)`, OS semigroup contraction, and Hamiltonian form gap. -/
theorem blockAvgPlaq_subseq_bernstein_and_hamiltonian_gap
    (S : ℕ → SpatialSlice) {β c_var A M : ℝ} (hβ : 0 < β) (hc : 0 < c_var) (hM : 0 < M)
    (E : ∀ k, PrincipalEigenpair (S k) β)
    (B : ∀ k, Finset (S k).Plaq) (hB : ∀ k, 0 < (B k).card)
    (hVar : ∀ k, c_var ≤ ‖blockAvgPlaqVec (S k) (E k) (B k)‖ ^ 2)
    (hDecay : ∀ k t : ℕ, corr (S k) (E k) (blockAvgPlaqVec (S k) (E k) (B k)) t ≤
      A * Real.exp (-M * (t : ℝ))) :
    let v := fun k => blockAvgPlaqVec (S k) (E k) (B k)
    let S_full : ℕ → ℕ → ℝ := fun k t => 1 + corr (S k) (E k) (v k) t
    ∃ (φ : ℕ → ℕ) (S_full_cont : ℕ → ℝ),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t))) ∧
      (∀ t : ℕ, |S_full_cont t - 1| ≤ A * Real.exp (-M * (t : ℝ))) ∧
      (∀ t : ℕ,
        0 < blockAvgLagRate β c_var ^ t * c_var ∧
        blockAvgLagRate β c_var ^ t * c_var ≤ S_full_cont t - 1) ∧
      IsCompletelyMonotone S_full_cont ∧
      (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure S_full_cont N))
        atTop (𝓝 (S_full_cont m))) ∧
      (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
        ν₁ (Set.Iio 0) = 0 → ν₂ (Set.Iio 0) = 0 →
        (∀ n : ℕ, S_full_cont n = laplaceCorr ν₁ (n : ℝ)) →
        (∀ n : ℕ, S_full_cont n = laplaceCorr ν₂ (n : ℝ)) →
        ∀ t : ℝ, 0 ≤ t → laplaceCorr ν₁ t = laplaceCorr ν₂ t) ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ n : ℕ, S_full_cont n = laplaceCorr ν (n : ℝ)) →
        vacMass ν = 1 →
        ν (Set.Ioo 0 M) = 0 ∧
        0 < ν (Set.Ici M) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f)) := by
  let v := fun k => blockAvgPlaqVec (S k) (E k) (B k)
  let S_corr : ℕ → ℕ → ℝ := fun k t => corr (S k) (E k) (v k) t
  let S_full : ℕ → ℕ → ℝ := fun k t => 1 + S_corr k t
  -- Every `S_corr k` is completely monotone (hence `0 ≤ S_corr k t ≤ S_corr k 0 ≤ 1`)
  have hcm_k : ∀ k, IsCompletelyMonotone (S_corr k) := fun k =>
    isCompletelyMonotone_blockAvgPlaq (S k) hβ.le (E k) (B k)
  have hS_nn : ∀ k t, 0 ≤ S_corr k t := fun k t => hcm_k k 0 t
  have hS_le_zero : ∀ k t, S_corr k t ≤ S_corr k 0 := by
    intro k t
    induction t with
    | zero => exact le_rfl
    | succ m ih =>
      have hdiff : 0 ≤ cmDiff 1 (S_corr k) m := hcm_k k 1 m
      simp only [cmDiff_succ, cmDiff_zero] at hdiff
      linarith
  have hS_bd : ∀ k t, |S_corr k t| ≤ 1 := by
    intro k t
    rw [abs_of_nonneg (hS_nn k t)]
    refine (hS_le_zero k t).trans ?_
    change corr (S k) (E k) (v k) 0 ≤ 1
    rw [corr_zero]
    unfold v blockAvgPlaqVec
    rw [centeredMark_norm_sq_eq_groundState_variance]
    let fObs := blockAvgPlaqObs (S k) (B k)
    have hbd : ∀ U, |fObs U| ≤ 1 := by
      intro U
      have hcard : (0 : ℝ) < ((B k).card : ℝ) := Nat.cast_pos.mpr (hB k)
      change |((B k).card : ℝ)⁻¹ * ∑ p ∈ B k, halfReTr (plaqHolonomy (S k) U p)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcard)]
      calc ((B k).card : ℝ)⁻¹ * |∑ p ∈ B k, halfReTr (plaqHolonomy (S k) U p)|
          ≤ ((B k).card : ℝ)⁻¹ * ∑ p ∈ B k, |halfReTr (plaqHolonomy (S k) U p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
        _ ≤ ((B k).card : ℝ)⁻¹ * ∑ _p ∈ B k, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun p _ => abs_le.mpr (halfReTr_mem_Icc _))
              (inv_nonneg.mpr hcard.le)
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard.ne']
    refine (ProbabilityTheory.variance_le_expectation_sq fObs.measurable'.aestronglyMeasurable).trans ?_
    calc ∫ U, (fObs U) ^ 2 ∂(groundStateMeasure (E k))
        ≤ ∫ _U, (1 : ℝ) ∂(groundStateMeasure (E k)) := by
          refine integral_mono ?_ (integrable_const 1) fun U => ?_
          · refine Integrable.of_bound (fObs.measurable'.pow_const 2).aestronglyMeasurable 1
              (Eventually.of_forall fun U' => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            nlinarith [hbd U', abs_nonneg (fObs U')]
          · rw [← sq_abs]; nlinarith [hbd U, abs_nonneg (fObs U)]
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  -- Extract convergent subsequence of `S_corr` via Tychonoff / `exists_continuum_schwinger_subsequence`
  obtain ⟨φ, S_cont, _c_cont, hφ_mono, hS_lim, _hc_lim⟩ :=
    MathIR.YM.ContinuumOSSubsequenceAndMassGap.exists_continuum_schwinger_subsequence
      S_corr (fun _ => (0 : ℝ)) 1 hS_bd (fun _ => by norm_num)
  let S_full_cont : ℕ → ℝ := fun t => 1 + S_cont t
  have hS_full_lim : ∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t)) :=
    fun t => tendsto_const_nhds.add (hS_lim t)
  have hcm_full : IsCompletelyMonotone S_full_cont :=
    isCompletelyMonotone_one_add (isCompletelyMonotone_of_tendsto (fun j => hcm_k (φ j)) hS_lim)
  have hSurv : ∀ t : ℕ,
      0 < blockAvgLagRate β c_var ^ t * c_var ∧
      blockAvgLagRate β c_var ^ t * c_var ≤ S_full_cont t - 1 := by
    intro t
    have hpos : 0 < blockAvgLagRate β c_var ^ t * c_var :=
      mul_pos (pow_pos (blockAvgLagRate_pos hβ hc) t) hc
    have hle : blockAvgLagRate β c_var ^ t * c_var ≤ S_cont t :=
      ge_of_tendsto' (hS_lim t) fun j =>
        blockAvgPlaq_allLag_survival_of_var (S (φ j)) hβ hc (E (φ j)) (B (φ j)) (hB (φ j)) (hVar (φ j)) t
    exact ⟨hpos, by dsimp [S_full_cont]; linarith⟩
  have hDec_lim : ∀ t : ℕ, |S_full_cont t - 1| ≤ A * Real.exp (-M * (t : ℝ)) := by
    intro t
    have hnn : 0 ≤ S_cont t := ge_of_tendsto' (hS_lim t) (fun j => hS_nn (φ j) t)
    have hle : S_cont t ≤ A * Real.exp (-M * (t : ℝ)) :=
      le_of_tendsto' (hS_lim t) (fun j => hDecay (φ j) t)
    have hsub : S_full_cont t - 1 = S_cont t := by dsimp [S_full_cont]; ring
    rw [hsub, abs_of_nonneg hnn]
    exact hle
  have hDec_sub : ∀ n : ℕ, S_full_cont n - (1 : ℝ) ^ 2 ≤ A * Real.exp (-M * (n : ℝ)) := fun n => by
    rw [one_pow]; exact (le_abs_self _).trans (hDec_lim n)
  obtain ⟨hBern, hUniq, hGapBridge⟩ :=
    continuum_cm_bernstein_and_mass_gap_bridge S_full_cont 1 A M hcm_full hM hDec_sub
  refine ⟨φ, S_full_cont, hφ_mono, hS_full_lim, hDec_lim, hSurv, hcm_full, hBern,
    fun ν₁ ν₂ _ _ h1 h2 hR1 hR2 => (hUniq ν₁ ν₂ h1 h2 hR1 hR2).2, ?_⟩
  intro ν _ hsupp hRep hVac
  obtain ⟨hgap, hsemi, hham⟩ := hGapBridge ν hsupp hRep (by rw [one_pow, hVac])
  have hpos_exc : 0 < ν (Set.Ici M) := by
    by_contra hnot
    have hIci0 : ν (Set.Ici M) = 0 := le_antisymm (not_lt.mp hnot) bot_le
    have hIoi0 : ν (Set.Ioi (0 : ℝ)) = 0 := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) M ∪ Set.Ici M := by
        ext E
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
        constructor
        · intro hE
          rcases lt_or_ge E M with hlt | hge
          · exact Or.inl ⟨hE, hlt⟩
          · exact Or.inr hge
        · rintro (⟨hE, _⟩ | hge)
          · exact hE
          · exact lt_of_lt_of_le hM hge
      rw [hunion]
      exact le_antisymm ((measure_union_le _ _).trans (by rw [hgap, hIci0, add_zero])) bot_le
    have h0_eq : S_full_cont 0 - 1 = 0 := by
      rw [hRep 0, ← hVac, laplaceCorr_sub_vacMass_eq_setIntegral_Ioi hsupp (by norm_num : (0 : ℝ) ≤ (0 : ℕ))]
      simp [Measure.restrict_eq_zero.mpr hIoi0]
    linarith [(hSurv 0).1, (hSurv 0).2]
  exact ⟨hgap, hpos_exc, hsemi, hham⟩

#print axioms blockAvgPlaq_readout_all_beta
#print axioms blockAvgPlaq_lag1_survival_of_var
#print axioms blockAvgPlaq_allLag_survival_of_var
#print axioms blockAvgPlaq_allLag_survival_of_susceptibility
#print axioms isCompletelyMonotone_blockAvgPlaq
#print axioms isCompletelyMonotone_smearedSinglePlaq
#print axioms blockAvgPlaq_subseq_bernstein_and_hamiltonian_gap

end MathIR.YM.SU2BlockAvgPositiveLagAndBernsteinBridge
