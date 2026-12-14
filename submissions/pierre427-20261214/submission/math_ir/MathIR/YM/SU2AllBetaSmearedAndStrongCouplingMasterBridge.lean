import MathIR.YM.SU2ContinuumFullBernsteinOSBridge

/-!
  MathIR/YM/SU2AllBetaSmearedAndStrongCouplingMasterBridge.lean
  -------------------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Crossword Round 5 **Unified Master Anchor Bridge** bundling Session 4's Rounds 1–4 deliverables
  (`SU2ContinuumCrosswordBridge`, `SU2StrongCouplingFullOSPackage`,
   `SU2BlockAvgPositiveLagAndBernsteinBridge`, `SU2ContinuumFullBernsteinOSBridge`) together with
  the all-`β > 0` APE-smeared plaquette positive-lag + Bernstein–Widder spectral-measure package:

  1. **All-`β ≥ 0` APE-Smeared Single-Plaquette Positive-Lag Survival
     (`smearedSinglePlaq_allLag_survival_of_dirichlet`):**
     For every `SpatialSlice S`, `0 ≤ β`, `E : PrincipalEigenpair S β`, APE smearing parameter
     `α : ℝ`, depth `n : ℕ`, plaquette `p : S.Plaq`, variance floor `0 < c_var ≤ ‖v‖²`, and
     Dirichlet survival ratio `0 < r` (`oneStepDirichletEnergy S E v ≤ (1 - r) * ‖v‖²`):
       `0 < r ^ t * c_var ∧ r ^ t * c_var ≤ corr S E (smearedSinglePlaqVec S E α n p) t`
     for every lag `t : ℕ`.

  2. **All-`β ≥ 0` APE-Smeared Plaquette Subsequential Bernstein–Widder & Hamiltonian Gap
     (`smearedSinglePlaq_subseq_bernstein_and_hamiltonian_gap`):**
     Given any sequence `(S k)` with uniform variance floor `0 < c_var`, uniform Dirichlet survival
     ratio `0 < r`, and uniform exponential decay `≤ A * exp (-M * t)` (`0 < M`), extracts a
     subsequential limit `S_full_cont` of `1 + corr (S k) (E k) (smearedSinglePlaqVec ...)` with:
     - strict all-lag positive survival `0 < r ^ t * c_var ≤ S_full_cont t - 1`,
     - complete monotonicity `IsCompletelyMonotone S_full_cont`,
     - Bernstein–Widder weak moment convergence & spectral-measure uniqueness,
     - spectral gap `ν (Set.Ioo 0 M) = 0`, strictly positive excited weight `0 < ν (Set.Ici M)`,
       OS semigroup contraction, and Hamiltonian form gap `M * ‖f‖² ≤ osHamiltonianForm ν f`.

  3. **Unified Master Theorem (`su2_allBeta_smeared_and_strongCoupling_master_bridge`):**
     Combines in a single entry point:
     - **Branch A (100% zero-hypothesis strong coupling on `0 < β < 1 / 7`):**
       full OS + all-lag positive survival + complete monotonicity + Bernstein–Widder +
       spectral gap + `0 < ν (Ici M_lat)` + OS semigroup + Hamiltonian form gap
       (`strongCoupling_full_os_package`);
     - **Branch B (All-`β > 0` APE-smeared plaquette complete monotonicity + positive-lag +
       Bernstein–Widder + Hamiltonian gap):**
       unconditional `IsCompletelyMonotone (corr S E (smearedSinglePlaqVec S E α n p))` at all
       `β > 0` and all APE depths `n : ℕ`, plus `smearedSinglePlaq_subseq_bernstein_and_hamiltonian_gap`.

  `what_it_does_not_establish`:
  - Branch A is 100% unconditional on `0 < β < 1 / 7` (fixed lattice spacing `a = 1`).
  - Branch B takes the uniform APE-smeared variance floor `c_var`, Dirichlet survival ratio `r`,
    and exponential decay rate `M > 0` as explicit inputs at general `β > 0`; discharging those
    unconditionally along `β → ∞` remains the open 4D continuum Yang–Mills problem.
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory ProbabilityTheory Set
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2HaarWeylPushforward (halfReTr_mem_Icc)
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap (canonicalPrincipalEigenpair)
open MathIR.YM.SU2WilsonKLSusceptibility
  (corr corr_zero corr_pow_lower_of_first_ratio)
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.YM.SU2WilsonLocalDirichletUniform
open MathIR.YM.SU2WilsonProjectedPivotVariance (projectedPivotRadius)
open MathIR.YM.SU2WilsonPlaquetteVarianceFloor
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.ContinuumOSHamiltonianAndSpectralGap
open MathIR.YM.ContinuumBernsteinWidderSpectralBridge
open MathIR.YM.SU2StrongCouplingFullOSPackage
open MathIR.YM.SU2BlockAvgPositiveLagAndBernsteinBridge
open MathIR.YM.SU2ContinuumFullBernsteinOSBridge

namespace MathIR.YM.SU2AllBetaSmearedAndStrongCouplingMasterBridge

/-! ## 1. All-`β ≥ 0` APE-smeared plaquette all-lag survival & Bernstein–Widder spectral gap -/

/-- **All-`β ≥ 0` APE-smeared single-plaquette positive-lag survival:**
from a variance floor `0 < c_var ≤ ‖v‖²` and one-step Dirichlet survival ratio
`oneStepDirichletEnergy S E v ≤ (1 - r) * ‖v‖²` (`0 < r`), proves strict positive-lag
survival `0 < r ^ t * c_var ≤ corr S E v t` for every `t : ℕ`. -/
theorem smearedSinglePlaq_allLag_survival_of_dirichlet
    (S : SpatialSlice) {β α c_var r : ℝ} (hβ : 0 ≤ β) (hc : 0 < c_var) (hr : 0 < r)
    (E : PrincipalEigenpair S β) (n : ℕ) (p : S.Plaq)
    (hVar : c_var ≤ ‖smearedSinglePlaqVec S E α n p‖ ^ 2)
    (hDir : oneStepDirichletEnergy S E (smearedSinglePlaqVec S E α n p) ≤
      (1 - r) * ‖smearedSinglePlaqVec S E α n p‖ ^ 2) :
    ∀ t : ℕ,
      0 < r ^ t * c_var ∧
      r ^ t * c_var ≤ corr S E (smearedSinglePlaqVec S E α n p) t := by
  let v := smearedSinglePlaqVec S E α n p
  have hv_orth : ⟪psi0Phys S E, v⟫ = 0 := smearedSinglePlaqVec_orth S E α n p
  have hlag1 : r * corr S E v 0 ≤ corr S E v 1 := by
    unfold oneStepDirichletEnergy at hDir
    rw [corr_zero] at hDir ⊢
    linarith
  intro t
  refine ⟨mul_pos (pow_pos hr t) hc, ?_⟩
  cases t with
  | zero =>
    rw [pow_zero, one_mul, corr_zero]
    exact hVar
  | succ m =>
    have hpow := corr_pow_lower_of_first_ratio S hβ E v hv_orth m hr hlag1
    rw [corr_zero] at hpow
    exact (mul_le_mul_of_nonneg_left hVar (pow_nonneg hr.le (m + 1))).trans hpow

/-- **All-`β ≥ 0` APE-smeared plaquette subsequential Bernstein–Widder & Hamiltonian gap:**
for any sequence `(S k)` of spatial slices at coupling `0 ≤ β` and APE depth `n : ℕ` with uniform
variance floor `0 < c_var`, uniform Dirichlet survival ratio `0 < r`, and uniform exponential decay
`≤ A * exp (-M * t)` (`0 < M`), extracts a subsequential limit `S_full_cont` of
`1 + corr (S k) (E k) (smearedSinglePlaqVec (S k) (E k) α n (p k)) t` with all-lag positive
survival, complete monotonicity, Bernstein–Widder weak moment convergence, spectral-measure
uniqueness, spectral gap `ν (Ioo 0 M) = 0`, `0 < ν (Ici M)`, OS semigroup contraction, and
Hamiltonian form gap `M * ‖f‖² ≤ osHamiltonianForm ν f`. -/
theorem smearedSinglePlaq_subseq_bernstein_and_hamiltonian_gap
    (S : ℕ → SpatialSlice) {β α c_var r A M : ℝ}
    (hβ : 0 ≤ β) (hc : 0 < c_var) (hr : 0 < r) (hM : 0 < M)
    (E : ∀ k, PrincipalEigenpair (S k) β) (n : ℕ) (p : ∀ k, (S k).Plaq)
    (hVar : ∀ k, c_var ≤ ‖smearedSinglePlaqVec (S k) (E k) α n (p k)‖ ^ 2)
    (hDir : ∀ k, oneStepDirichletEnergy (S k) (E k) (smearedSinglePlaqVec (S k) (E k) α n (p k)) ≤
      (1 - r) * ‖smearedSinglePlaqVec (S k) (E k) α n (p k)‖ ^ 2)
    (hDecay : ∀ k t : ℕ, corr (S k) (E k) (smearedSinglePlaqVec (S k) (E k) α n (p k)) t ≤
      A * Real.exp (-M * (t : ℝ))) :
    let v := fun k => smearedSinglePlaqVec (S k) (E k) α n (p k)
    let S_full : ℕ → ℕ → ℝ := fun k t => 1 + corr (S k) (E k) (v k) t
    ∃ (φ : ℕ → ℕ) (S_full_cont : ℕ → ℝ),
      StrictMono φ ∧
      (∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t))) ∧
      (∀ t : ℕ, |S_full_cont t - 1| ≤ A * Real.exp (-M * (t : ℝ))) ∧
      (∀ t : ℕ, 0 < r ^ t * c_var ∧ r ^ t * c_var ≤ S_full_cont t - 1) ∧
      IsCompletelyMonotone S_full_cont ∧
      (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure S_full_cont N))
        atTop (𝓝 (S_full_cont m))) ∧
      (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
        ν₁ (Set.Iio 0) = 0 → ν₂ (Set.Iio 0) = 0 →
        (∀ m : ℕ, S_full_cont m = laplaceCorr ν₁ (m : ℝ)) →
        (∀ m : ℕ, S_full_cont m = laplaceCorr ν₂ (m : ℝ)) →
        ∀ t : ℝ, 0 ≤ t → laplaceCorr ν₁ t = laplaceCorr ν₂ t) ∧
      (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
        (∀ m : ℕ, S_full_cont m = laplaceCorr ν (m : ℝ)) →
        vacMass ν = 1 →
        ν (Set.Ioo 0 M) = 0 ∧
        0 < ν (Set.Ici M) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
          ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M * t) * ‖f‖) ∧
        (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
          M * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f)) := by
  let v := fun k => smearedSinglePlaqVec (S k) (E k) α n (p k)
  let S_corr : ℕ → ℕ → ℝ := fun k t => corr (S k) (E k) (v k) t
  let S_full : ℕ → ℕ → ℝ := fun k t => 1 + S_corr k t
  have hcm_k : ∀ k, IsCompletelyMonotone (S_corr k) := fun k =>
    isCompletelyMonotone_smearedSinglePlaq (S k) hβ (E k) n (p k)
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
    unfold v smearedSinglePlaqVec
    rw [centeredMark_norm_sq_eq_groundState_variance]
    let fObs := smearedSpatialPlaquetteObs (S k) α n (p k)
    have hbd : ∀ U, |fObs U| ≤ 1 := fun U =>
      abs_le.mpr (halfReTr_mem_Icc _)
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
  obtain ⟨φ, S_cont, _c_cont, hφ_mono, hS_lim, _hc_lim⟩ :=
    MathIR.YM.ContinuumOSSubsequenceAndMassGap.exists_continuum_schwinger_subsequence
      S_corr (fun _ => (0 : ℝ)) 1 hS_bd (fun _ => by norm_num)
  let S_full_cont : ℕ → ℝ := fun t => 1 + S_cont t
  have hS_full_lim : ∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t)) :=
    fun t => tendsto_const_nhds.add (hS_lim t)
  have hcm_full : IsCompletelyMonotone S_full_cont :=
    isCompletelyMonotone_one_add (isCompletelyMonotone_of_tendsto (fun j => hcm_k (φ j)) hS_lim)
  have hSurv : ∀ t : ℕ, 0 < r ^ t * c_var ∧ r ^ t * c_var ≤ S_full_cont t - 1 := by
    intro t
    have hpos : 0 < r ^ t * c_var := mul_pos (pow_pos hr t) hc
    have hle : r ^ t * c_var ≤ S_cont t :=
      ge_of_tendsto' (hS_lim t) fun j =>
        (smearedSinglePlaq_allLag_survival_of_dirichlet (S (φ j)) hβ hc hr (E (φ j)) n (p (φ j))
          (hVar (φ j)) (hDir (φ j)) t).2
    exact ⟨hpos, by dsimp [S_full_cont]; linarith⟩
  have hDec_lim : ∀ t : ℕ, |S_full_cont t - 1| ≤ A * Real.exp (-M * (t : ℝ)) := by
    intro t
    have hnn : 0 ≤ S_cont t := ge_of_tendsto' (hS_lim t) (fun j => hS_nn (φ j) t)
    have hle : S_cont t ≤ A * Real.exp (-M * (t : ℝ)) :=
      le_of_tendsto' (hS_lim t) (fun j => hDecay (φ j) t)
    have hsub : S_full_cont t - 1 = S_cont t := by dsimp [S_full_cont]; ring
    rw [hsub, abs_of_nonneg hnn]
    exact hle
  have hDec_sub : ∀ m : ℕ, S_full_cont m - (1 : ℝ) ^ 2 ≤ A * Real.exp (-M * (m : ℝ)) := fun m => by
    rw [one_pow]; exact (le_abs_self _).trans (hDec_lim m)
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
      rw [hRep 0, ← hVac,
        laplaceCorr_sub_vacMass_eq_setIntegral_Ioi hsupp (by norm_num : (0 : ℝ) ≤ (0 : ℕ))]
      simp [Measure.restrict_eq_zero.mpr hIoi0]
    linarith [(hSurv 0).1, (hSurv 0).2]
  exact ⟨hgap, hpos_exc, hsemi, hham⟩

/-! ## 2. Unified Master Anchor Theorem (Strong Coupling `0 < β < 1/7` + All-`β > 0` APE-Smeared) -/

/-- **Unified Master Anchor Bridge:**
bundles BOTH:
1. **100% zero-hypothesis strong-coupling `0 < β_sc < 1/7` full OS + all-lag positive survival +
   complete monotonicity + Bernstein–Widder + spectral gap + `0 < ν (Ici M_lat)` + OS semigroup +
   Hamiltonian form gap** (`strongCoupling_full_os_package`), AND
2. **All-`β > 0` APE-smeared plaquette complete monotonicity + all-lag positive survival +
   subsequential Bernstein–Widder + spectral-measure uniqueness + spectral gap + `0 < ν (Ici M)` +
   OS semigroup + Hamiltonian form gap** (`isCompletelyMonotone_smearedSinglePlaq` +
   `smearedSinglePlaq_subseq_bernstein_and_hamiltonian_gap`). -/
theorem su2_allBeta_smeared_and_strongCoupling_master_bridge
    -- Strong-coupling parameter (ZERO external hypotheses beyond `0 < β_sc < 1/7`)
    {β_sc : ℝ} (hβ_sc : 0 < β_sc) (h7 : 7 * β_sc < 1)
    -- All-`β > 0` APE-smeared sequence parameters
    (S : ℕ → SpatialSlice) {β α c_var r A M : ℝ}
    (hβ : 0 < β) (hc : 0 < c_var) (hr : 0 < r) (hM : 0 < M)
    (E : ∀ k, PrincipalEigenpair (S k) β) (n : ℕ) (p : ∀ k, (S k).Plaq)
    (hVar : ∀ k, c_var ≤ ‖smearedSinglePlaqVec (S k) (E k) α n (p k)‖ ^ 2)
    (hDir : ∀ k, oneStepDirichletEnergy (S k) (E k) (smearedSinglePlaqVec (S k) (E k) α n (p k)) ≤
      (1 - r) * ‖smearedSinglePlaqVec (S k) (E k) α n (p k)‖ ^ 2)
    (hDecay : ∀ k t : ℕ, corr (S k) (E k) (smearedSinglePlaqVec (S k) (E k) α n (p k)) t ≤
      A * Real.exp (-M * (t : ℝ))) :
    -- Branch A: 100% zero-hypothesis strong-coupling full OS package on `0 < β_sc < 1/7`
    (let L : ℕ → ℕ := fun k => k + 3
     let S_sl : ℕ → SpatialSlice := fun k => spatialTorus3D (L k)
     let E_sc : ∀ k, PrincipalEigenpair (S_sl k) β_sc :=
       fun k => canonicalPrincipalEigenpair (S_sl k) β_sc
     let p0 : ∀ k, (S_sl k).Plaq := fun _ => ((0, 0, 0), 0)
     let v_sc : ∀ k, physSubspace (S_sl k) :=
       fun k => smearedSinglePlaqVec (S_sl k) (E_sc k) 0 0 (p0 k)
     let S_full_sc : ℕ → ℕ → ℝ := fun k t => 1 + corr (S_sl k) (E_sc k) (v_sc k) t
     let M_lat : ℝ := -Real.log (7 * β_sc)
     0 < M_lat ∧
     ∃ (φ_sc : ℕ → ℕ) (S_full_cont_sc : ℕ → ℝ),
       StrictMono φ_sc ∧
       (∀ t : ℕ, Tendsto (fun j => S_full_sc (φ_sc j) t) atTop (𝓝 (S_full_cont_sc t))) ∧
       (∀ t : ℕ, |S_full_cont_sc t - 1| ≤ Real.exp (-M_lat * (t : ℝ))) ∧
       (∀ t : ℕ,
         0 < mathirPlaqLagRate β_sc ^ t * (projectedPivotRadius β_sc ^ 2 / 2) ∧
         mathirPlaqLagRate β_sc ^ t * (projectedPivotRadius β_sc ^ 2 / 2) ≤ S_full_cont_sc t - 1) ∧
       IsCompletelyMonotone S_full_cont_sc ∧
       (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure S_full_cont_sc N))
         atTop (𝓝 (S_full_cont_sc m))) ∧
       (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
         (∀ m : ℕ, S_full_cont_sc m = laplaceCorr ν (m : ℝ)) →
         vacMass ν = 1 →
         ν (Set.Ioo 0 M_lat) = 0 ∧
         0 < ν (Set.Ici M_lat) ∧
         (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
           ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M_lat * t) * ‖f‖) ∧
         (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
           M_lat * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f))) ∧
    -- Branch B: All-`β > 0` APE-smeared complete monotonicity + positive-lag + Bernstein–Widder + Hamiltonian gap
    (∀ k, IsCompletelyMonotone (corr (S k) (E k) (smearedSinglePlaqVec (S k) (E k) α n (p k)))) ∧
    (let v := fun k => smearedSinglePlaqVec (S k) (E k) α n (p k)
     let S_full : ℕ → ℕ → ℝ := fun k t => 1 + corr (S k) (E k) (v k) t
     ∃ (φ : ℕ → ℕ) (S_full_cont : ℕ → ℝ),
       StrictMono φ ∧
       (∀ t : ℕ, Tendsto (fun j => S_full (φ j) t) atTop (𝓝 (S_full_cont t))) ∧
       (∀ t : ℕ, |S_full_cont t - 1| ≤ A * Real.exp (-M * (t : ℝ))) ∧
       (∀ t : ℕ, 0 < r ^ t * c_var ∧ r ^ t * c_var ≤ S_full_cont t - 1) ∧
       IsCompletelyMonotone S_full_cont ∧
       (∀ m : ℕ, Tendsto (fun N : ℕ => ∫ x, x ^ m ∂(bernsteinMeasure S_full_cont N))
         atTop (𝓝 (S_full_cont m))) ∧
       (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
         ν₁ (Set.Iio 0) = 0 → ν₂ (Set.Iio 0) = 0 →
         (∀ m : ℕ, S_full_cont m = laplaceCorr ν₁ (m : ℝ)) →
         (∀ m : ℕ, S_full_cont m = laplaceCorr ν₂ (m : ℝ)) →
         ∀ t : ℝ, 0 ≤ t → laplaceCorr ν₁ t = laplaceCorr ν₂ t) ∧
       (∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (hsupp : ν (Set.Iio 0) = 0),
         (∀ m : ℕ, S_full_cont m = laplaceCorr ν (m : ℝ)) →
         vacMass ν = 1 →
         ν (Set.Ioo 0 M) = 0 ∧
         0 < ν (Set.Ici M) ∧
         (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → ∀ (t : ℝ) (ht : 0 ≤ t),
           ‖osSemigroup ν hsupp t ht f‖ ≤ Real.exp (-M * t) * ‖f‖) ∧
         (∀ (f : Lp ℝ 2 ν), ⟪f, osVacuum ν⟫ = 0 → osHamiltonianFormDomain ν f →
           M * ‖f‖ ^ 2 ≤ osHamiltonianForm ν f))) := by
  refine ⟨?_, fun k => isCompletelyMonotone_smearedSinglePlaq (S k) hβ.le (E k) n (p k),
    smearedSinglePlaq_subseq_bernstein_and_hamiltonian_gap S hβ.le hc hr hM E n p hVar hDir hDecay⟩
  obtain ⟨hM_lat, φ_sc, S_full_cont_sc, hφ_mono, hLim, hDec, hSurv, hCM, hBern, _hUniq, hSpec⟩ :=
    strongCoupling_full_os_package hβ_sc h7
  exact ⟨hM_lat, φ_sc, S_full_cont_sc, hφ_mono, hLim, hDec, hSurv, hCM, hBern, hSpec⟩

#print axioms smearedSinglePlaq_allLag_survival_of_dirichlet
#print axioms smearedSinglePlaq_subseq_bernstein_and_hamiltonian_gap
#print axioms su2_allBeta_smeared_and_strongCoupling_master_bridge

end MathIR.YM.SU2AllBetaSmearedAndStrongCouplingMasterBridge
