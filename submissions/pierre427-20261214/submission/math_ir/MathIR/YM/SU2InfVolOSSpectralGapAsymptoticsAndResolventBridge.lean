/-
  MathIR/YM/SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.lean
  ------------------------------------------------------------------
  Wave 16: Infinite-Volume 4D SU(2) OS Mass-Gap `β → 0⁺` Divergence,
  Anti-Monotonicity, Axial vs. All-Links Gap Separation & Target-Gap
  Semigroup/Resolvent Decay Master Theorems.

  This module builds directly on Wave 15
  (`MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge`) to
  establish the quantitative strong-coupling asymptotics of the
  infinite-volume 4D `SU(2)` Osterwalder–Schrader spectral gap:

  1. **Section 1 — Exact Strong-Coupling Mass-Gap Functions & `β → 0⁺`
     Divergence:**
     - `allLinksMassGap β := -Real.log (9 * β)` (4D all-links, `0 < β < 1/9`)
     - `axialMassGap β := -Real.log (7 * β)` (4D axial gauge, `0 < β < 1/7`)
     - Strict positivity (`allLinksMassGap_pos`, `axialMassGap_pos`),
       strict anti-monotonicity (`allLinksMassGap_strictAnti`,
       `axialMassGap_strictAnti`), exact constant gap separation
       `axialMassGap β - allLinksMassGap β = Real.log (9 / 7) > 0`
       (`axialMassGap_sub_allLinksMassGap`,
       `allLinksMassGap_lt_axialMassGap`),
     - Explicit threshold bounds (`le_allLinksMassGap_of_le_exp_neg`,
       `le_axialMassGap_of_le_exp_neg`), and
     - Exact `β → 0⁺` divergence to `+∞` (`tendsto_allLinksMassGap_atTop`,
       `tendsto_axialMassGap_atTop`).

  2. **Section 2 — Monotonicity Lifting & Target-Gap Infinite-Volume OS
     Semigroup / Generator / Resolvent Master Theorems:**
     - `os_spectral_bounds_mono_of_le`: any lower bound `M ≤ m` lifts
       semigroup norm contraction `‖T_t ψ‖ ≤ e^{-mt} ‖ψ‖`, generator
       coercivity `m ‖ψ‖² ≤ ⟪ψ, H ψ⟫`, and resolvent decay
       `‖(H + λ)⁻¹ ψ‖ ≤ (λ + m)⁻¹ ‖ψ‖` (`λ > -m`) cleanly to `M`.
     - `wilson_4d_allLinks_infVol_os_target_gap_master`: for any target
       mass gap `M > 0` and `0 < β < min (1 / 9) (Real.exp (-M) / 9)`,
       the 4D all-links infinite-volume OS Hilbert space `H_∞` and
       semigroup `T_t` satisfy `M * ‖ψ‖² ≤ ⟪ψ, H ψ⟫`,
       `‖T_t ψ‖ ≤ Real.exp (-M * t) * ‖ψ‖`, and
       `‖osResolvent T lam ψ‖ ≤ (1 / (lam + M)) * ‖ψ‖` for all `lam > -M`.
     - `wilson_4d_axial_infVol_os_target_gap_master`: exact same package
       in 4D axial gauge for `0 < β < min (1 / 7) (Real.exp (-M) / 7)`.

  ## `what_it_does_not_establish`
  - **Fixed-lattice strong-coupling asymptotics only (`β → 0⁺` inside
    `β < 1/9, 1/7`):** The divergence `m_lat(β) → +∞` as `β → 0⁺` is the
    standard strong-coupling lattice mass-gap growth on a fixed lattice
    spacing `a = 1`.
  - **Continuum limit remains open:** Constructing the 4D continuum
    Yang–Mills theory requires taking the weak-coupling limit `β → +∞`
    with lattice spacing `a(β) → 0` and proving a positive physical mass
    gap `m_lat(β) / a(β) → m_phys > 0`, which is NOT established here.
  - **Inherited Wave 15 hypotheses:** Finite-volume reflection positivity
    (`hRP`), symmetry (`hSymm`), continuous-time semigroup lift (`S`,
    `hCont`), and correlator identification (`hCorr_eq`) remain explicit
    hypotheses of the master theorems.
-/

import MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge

set_option autoImplicit false

namespace MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
open MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge
open MathIR.YM.SU2Unconditional4DWilsonBoundaryUniquenessBridge
open MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge
open MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OSContinuousSemigroupAndTightness
open MathIR.YM.OSSpectralMeasureAndGenerator
open MathIR.YM.WilsonContinuumLimitOSReconstruction
open MathIR.YM.WilsonStrongCouplingAndOSSpectral
open MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge

-- ============================================================================
-- Section 1: Exact Strong-Coupling Mass-Gap Functions & `β → 0⁺` Divergence
-- ============================================================================

section MassGapAsymptotics

/-- Certified 4D all-links strong-coupling mass gap `m_all(β) = -log (9 β)`. -/
noncomputable def allLinksMassGap (β : ℝ) : ℝ :=
  -Real.log (9 * β)

/-- Certified 4D axial-gauge strong-coupling mass gap `m_ax(β) = -log (7 β)`. -/
noncomputable def axialMassGap (β : ℝ) : ℝ :=
  -Real.log (7 * β)

/-- Strict positivity of `allLinksMassGap β` on `0 < β < 1 / 9`. -/
theorem allLinksMassGap_pos {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9) :
    0 < allLinksMassGap β := by
  unfold allLinksMassGap
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

/-- Strict positivity of `axialMassGap β` on `0 < β < 1 / 7`. -/
theorem axialMassGap_pos {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7) :
    0 < axialMassGap β := by
  unfold axialMassGap
  exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))

/-- Strict anti-monotonicity of `allLinksMassGap` on `(0, ∞)`. -/
theorem allLinksMassGap_strictAnti {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ < β₂) :
    allLinksMassGap β₂ < allLinksMassGap β₁ := by
  unfold allLinksMassGap
  have hlog : Real.log (9 * β₁) < Real.log (9 * β₂) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

/-- Strict anti-monotonicity of `axialMassGap` on `(0, ∞)`. -/
theorem axialMassGap_strictAnti {β₁ β₂ : ℝ} (h1 : 0 < β₁) (h12 : β₁ < β₂) :
    axialMassGap β₂ < axialMassGap β₁ := by
  unfold axialMassGap
  have hlog : Real.log (7 * β₁) < Real.log (7 * β₂) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

/-- Exact constant separation `axialMassGap β - allLinksMassGap β = log (9 / 7)` for all `β > 0`. -/
theorem axialMassGap_sub_allLinksMassGap {β : ℝ} (hβ_pos : 0 < β) :
    axialMassGap β - allLinksMassGap β = Real.log (9 / 7) := by
  unfold axialMassGap allLinksMassGap
  have h9 : (9 * β : ℝ) ≠ 0 := by positivity
  have h7 : (7 * β : ℝ) ≠ 0 := by positivity
  have hdiv : (9 * β) / (7 * β) = (9 / 7 : ℝ) := by field_simp
  calc
    -Real.log (7 * β) - -Real.log (9 * β)
        = Real.log (9 * β) - Real.log (7 * β) := by ring
    _ = Real.log ((9 * β) / (7 * β)) := (Real.log_div h9 h7).symm
    _ = Real.log (9 / 7) := by rw [hdiv]

/-- Strict gap dominance: `allLinksMassGap β < axialMassGap β` for every `β > 0`. -/
theorem allLinksMassGap_lt_axialMassGap {β : ℝ} (hβ_pos : 0 < β) :
    allLinksMassGap β < axialMassGap β := by
  have hdiff := axialMassGap_sub_allLinksMassGap hβ_pos
  have hlog_pos : 0 < Real.log (9 / 7) := Real.log_pos (by norm_num)
  linarith

/-- Explicit coupling threshold for any target gap `M` in 4D all-links:
    `0 < β ≤ exp(-M) / 9 ⇒ M ≤ allLinksMassGap β`. -/
theorem le_allLinksMassGap_of_le_exp_neg {M β : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ Real.exp (-M) / 9) :
    M ≤ allLinksMassGap β := by
  unfold allLinksMassGap
  have h9β : 9 * β ≤ Real.exp (-M) := by linarith
  have hlog : Real.log (9 * β) ≤ Real.log (Real.exp (-M)) :=
    Real.log_le_log (by positivity) h9β
  rw [Real.log_exp] at hlog
  linarith

/-- Explicit coupling threshold for any target gap `M` in 4D axial gauge:
    `0 < β ≤ exp(-M) / 7 ⇒ M ≤ axialMassGap β`. -/
theorem le_axialMassGap_of_le_exp_neg {M β : ℝ} (hβ_pos : 0 < β)
    (hβ_le : β ≤ Real.exp (-M) / 7) :
    M ≤ axialMassGap β := by
  unfold axialMassGap
  have h7β : 7 * β ≤ Real.exp (-M) := by linarith
  have hlog : Real.log (7 * β) ≤ Real.log (Real.exp (-M)) :=
    Real.log_le_log (by positivity) h7β
  rw [Real.log_exp] at hlog
  linarith

/-- Strong-coupling `β → 0⁺` divergence of the 4D all-links mass gap to `+∞`. -/
theorem tendsto_allLinksMassGap_atTop :
    Tendsto allLinksMassGap (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hδ : 0 < Real.exp (-M) / 9 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with β hβ
  exact le_allLinksMassGap_of_le_exp_neg hβ.1 hβ.2.le

/-- Strong-coupling `β → 0⁺` divergence of the 4D axial-gauge mass gap to `+∞`. -/
theorem tendsto_axialMassGap_atTop :
    Tendsto axialMassGap (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  have hδ : 0 < Real.exp (-M) / 7 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with β hβ
  exact le_axialMassGap_of_le_exp_neg hβ.1 hβ.2.le

end MassGapAsymptotics

-- ============================================================================
-- Section 2: Infinite-Volume OS Semigroup & Resolvent Quantitative Decay
-- ============================================================================

section TargetGapMaster

/-- Monotonicity lifting for OS semigroup contraction, generator coercivity, and
    resolvent decay: any smaller spectral gap `M ≤ m` inherits all three bounds. -/
theorem os_spectral_bounds_mono_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : OSSemigroup H) (ψ : H) {M m : ℝ} (hMm : M ≤ m)
    (hSemi : ∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖)
    (hGen : ∀ v : H, HasOSGenerator T ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫)
    (hRes : ∀ lam : ℝ, -m < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) :
    (∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-M * t) * ‖ψ‖) ∧
    (∀ v : H, HasOSGenerator T ψ v → M * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -M < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + M)) * ‖ψ‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hexp : Real.exp (-m * t) ≤ Real.exp (-M * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact (hSemi t ht).trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg ψ))
  · intro v hv
    have hsq : M * ‖ψ‖ ^ 2 ≤ m * ‖ψ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hMm (sq_nonneg ‖ψ‖)
    exact hsq.trans (hGen v hv)
  · intro lam hlam
    have hlam_m : -m < lam := by linarith
    have hpos : 0 < lam + M := by linarith
    have hle : lam + M ≤ lam + m := by linarith
    have hinv : 1 / (lam + m) ≤ 1 / (lam + M) := one_div_le_one_div_of_le hpos hle
    exact (hRes lam hlam_m).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg ψ))

/-- **Master Theorem 1 — 4D All-Links Target-Gap Infinite-Volume OS Semigroup,
    Generator & Resolvent Decay:**
    For ANY target mass gap `M > 0`, whenever `0 < β < min (1 / 9) (Real.exp (-M) / 9)`,
    the infinite-volume 4D all-links `SU(2)` OS Hilbert space `H_∞` and contractive
    semigroup `T_t` satisfy:
    1. `M ≤ allLinksMassGap β`,
    2. `∀ t ≥ 0, ‖T.T t ψ‖ ≤ Real.exp (-M * t) * ‖ψ‖`,
    3. `∀ v, HasOSGenerator T ψ v → M * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`,
    4. `∀ lam > -M, ‖osResolvent T lam ψ‖ ≤ (1 / (lam + M)) * ‖ψ‖`. -/
theorem wilson_4d_allLinks_infVol_os_target_gap_master
    {α : Type*}
    (M β : ℝ) (_hM_pos : 0 < M) (hβ_pos : 0 < β)
    (hβ_lt : β < min (1 / 9) (Real.exp (-M) / 9))
    {Vg : ℕ → Type*} {Ng : ℕ → ℕ}
    {srcg dstg : ∀ k, Fin (Ng k) → Vg k}
    (P : ∀ k, Finset (Plaq (srcg k) (dstg k)))
    (hsimp : ∀ k, ∀ p ∈ P k, PlaqSimple p)
    (hdeg : ∀ k, ∀ i : Fin (Ng k), (incidentPlaqs (P k) i).card ≤ 6)
    (dist : ∀ k, Fin (Ng k) → Fin (Ng k) → ℕ)
    (hdist_self : ∀ k i, dist k i i = 0)
    (hdist_tri : ∀ k i j l, dist k i l ≤ dist k i j + dist k j l)
    (hdist_plaq : ∀ k, ∀ p ∈ P k, ∀ i j : Fin (Ng k),
      plaqHasLink i p = true → plaqHasLink j p = true → dist k i j ≤ 1)
    (Θ : ∀ k, ((Fin (Ng k) → SU2) → ℝ) → ((Fin (Ng k) → SU2) → ℝ))
    (B_obs : α → ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (hConv : ∀ i j, ∃ L,
      Tendsto (fun k => finVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j,
      finVolOSKernel (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k i j =
      finVolOSKernel (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k j i)
    (hRP : ∀ k (c : α →₀ ℝ),
      0 ≤ kernelBilin
        (finVolOSKernel (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k) c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) (S t x) y =
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) (S t x) (S t x) ≤
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) x x)
    (hCont : ∀ φ : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP),
      ContinuousOn (fun t =>
        (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
          Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr).T t φ) (Set.Ici 0))
    {ψ : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP)}
    {L_F M_G : ℝ} (hLF : 0 < L_F) (hMG : 0 < M_G)
    (F G : ℕ → ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (L : ℕ → ∀ k, Fin (Ng k) → ℝ)
    (S_G : ℕ → ∀ k, Finset (Fin (Ng k)))
    (hF : ∀ n k, Measurable (F n k)) (hG : ∀ n k, Measurable (G n k))
    (hL : ∀ n k, HasCoordChordalLip (F n k) (L n k))
    (hL_nn : ∀ n k i, 0 ≤ L n k i)
    (hL_sum : ∀ n k, ∑ i : Fin (Ng k), L n k i ≤ L_F)
    (hG_bd : ∀ n k U, |G n k U| ≤ M_G)
    (hG_supp : ∀ n k, ∀ i ∉ S_G n k, ∀ U u, G n k (Function.update U i u) = G n k U)
    (hsep : ∀ n k, ∀ i, L n k i ≠ 0 → n ≤ distSet (dist k) i (S_G n k))
    (E_FG E_F E_G : ℕ → ℝ)
    (hlim_FG : ∀ n, Tendsto
      (fun k => ∫ U, F n k U * G n k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 (E_FG n)))
    (hlim_F : ∀ n, Tendsto
      (fun k => ∫ U, F n k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 (E_F n)))
    (hlim_G : ∀ n, Tendsto
      (fun k => ∫ U, G n k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 (E_G n)))
    (hCorr_eq : ∀ n : ℕ,
      ⟪ψ, (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
        Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr).T (n : ℝ) ψ⟫ =
      E_FG n - E_F n * E_G n) :
    let T := infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
      Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr
    M ≤ allLinksMassGap β ∧
    (∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-M * t) * ‖ψ‖) ∧
    (∀ v : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP),
      HasOSGenerator T ψ v → M * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -M < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + M)) * ‖ψ‖) := by
  have hβ_19 : β < 1 / 9 := lt_of_lt_of_le hβ_lt (min_le_left _ _)
  have hβ_exp : β ≤ Real.exp (-M) / 9 := (lt_of_lt_of_le hβ_lt (min_le_right _ _)).le
  have hMm : M ≤ allLinksMassGap β := le_allLinksMassGap_of_le_exp_neg hβ_pos hβ_exp
  have hbase := wilson_4d_allLinks_infVol_os_hilbert_and_generator_gap_master
    β hβ_pos hβ_19 P hsimp hdeg dist hdist_self hdist_tri hdist_plaq
    Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr hCont
    hLF hMG F G L S_G hF hG hL hL_nn hL_sum hG_bd hG_supp hsep
    E_FG E_F E_G hlim_FG hlim_F hlim_G hCorr_eq
  have hlifted := os_spectral_bounds_mono_of_le
    (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
      Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr)
    ψ hMm hbase.2.1 hbase.2.2.1 hbase.2.2.2
  exact ⟨hMm, hlifted.1, hlifted.2.1, hlifted.2.2⟩

/-- **Master Theorem 2 — 4D Axial Gauge Target-Gap Infinite-Volume OS Semigroup,
    Generator & Resolvent Decay:**
    For ANY target mass gap `M > 0`, whenever `0 < β < min (1 / 7) (Real.exp (-M) / 7)`,
    the infinite-volume 4D axial-gauge `SU(2)` OS Hilbert space `H_∞` and contractive
    semigroup `T_t` satisfy:
    1. `M ≤ axialMassGap β`,
    2. `∀ t ≥ 0, ‖T.T t ψ‖ ≤ Real.exp (-M * t) * ‖ψ‖`,
    3. `∀ v, HasOSGenerator T ψ v → M * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`,
    4. `∀ lam > -M, ‖osResolvent T lam ψ‖ ≤ (1 / (lam + M)) * ‖ψ‖`. -/
theorem wilson_4d_axial_infVol_os_target_gap_master
    {α : Type*}
    (M β : ℝ) (_hM_pos : 0 < M) (hβ_pos : 0 < β)
    (hβ_lt : β < min (1 / 7) (Real.exp (-M) / 7))
    {Vg : ℕ → Type*} {Ng : ℕ → ℕ}
    {srcg dstg : ∀ k, Fin (Ng k) → Vg k}
    (P : ∀ k, Finset (Plaq (srcg k) (dstg k)))
    (hsimp : ∀ k, ∀ p ∈ P k, PlaqSimple p)
    (haxial : ∀ k, ∀ i : Fin (Ng k),
      (∑ j : Fin (Ng k), if i = j then 0 else (sharedPlaqs (P k) i j).card) ≤ 14)
    (dist : ∀ k, Fin (Ng k) → Fin (Ng k) → ℕ)
    (hdist_self : ∀ k i, dist k i i = 0)
    (hdist_tri : ∀ k i j l, dist k i l ≤ dist k i j + dist k j l)
    (hdist_plaq : ∀ k, ∀ p ∈ P k, ∀ i j : Fin (Ng k),
      plaqHasLink i p = true → plaqHasLink j p = true → dist k i j ≤ 1)
    (Θ : ∀ k, ((Fin (Ng k) → SU2) → ℝ) → ((Fin (Ng k) → SU2) → ℝ))
    (B_obs : α → ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (hConv : ∀ i j, ∃ L,
      Tendsto (fun k => finVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j,
      finVolOSKernel (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k i j =
      finVolOSKernel (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k j i)
    (hRP : ∀ k (c : α →₀ ℝ),
      0 ≤ kernelBilin
        (finVolOSKernel (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs k) c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) (S t x) y =
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) (S t x) (S t x) ≤
      kernelBilin (infVolOSKernel
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs) x x)
    (hCont : ∀ φ : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP),
      ContinuousOn (fun t =>
        (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
          Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr).T t φ) (Set.Ici 0))
    {ψ : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP)}
    {L_F M_G : ℝ} (hLF : 0 < L_F) (hMG : 0 < M_G)
    (F G : ℕ → ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (L : ℕ → ∀ k, Fin (Ng k) → ℝ)
    (S_G : ℕ → ∀ k, Finset (Fin (Ng k)))
    (hF : ∀ n k, Measurable (F n k)) (hG : ∀ n k, Measurable (G n k))
    (hL : ∀ n k, HasCoordChordalLip (F n k) (L n k))
    (hL_nn : ∀ n k i, 0 ≤ L n k i)
    (hL_sum : ∀ n k, ∑ i : Fin (Ng k), L n k i ≤ L_F)
    (hG_bd : ∀ n k U, |G n k U| ≤ M_G)
    (hG_supp : ∀ n k, ∀ i ∉ S_G n k, ∀ U u, G n k (Function.update U i u) = G n k U)
    (hsep : ∀ n k, ∀ i, L n k i ≠ 0 → n ≤ distSet (dist k) i (S_G n k))
    (E_FG E_F E_G : ℕ → ℝ)
    (hlim_FG : ∀ n, Tendsto
      (fun k => ∫ U, F n k U * G n k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 (E_FG n)))
    (hlim_F : ∀ n, Tendsto
      (fun k => ∫ U, F n k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 (E_F n)))
    (hlim_G : ∀ n, Tendsto
      (fun k => ∫ U, G n k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 (E_G n)))
    (hCorr_eq : ∀ n : ℕ,
      ⟪ψ, (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
        Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr).T (n : ℝ) ψ⟫ =
      E_FG n - E_F n * E_G n) :
    let T := infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
      Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr
    M ≤ axialMassGap β ∧
    (∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-M * t) * ‖ψ‖) ∧
    (∀ v : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP),
      HasOSGenerator T ψ v → M * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -M < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + M)) * ‖ψ‖) := by
  have hβ_17 : β < 1 / 7 := lt_of_lt_of_le hβ_lt (min_le_left _ _)
  have hβ_exp : β ≤ Real.exp (-M) / 7 := (lt_of_lt_of_le hβ_lt (min_le_right _ _)).le
  have hMm : M ≤ axialMassGap β := le_axialMassGap_of_le_exp_neg hβ_pos hβ_exp
  have hbase := wilson_4d_axial_infVol_os_hilbert_and_generator_gap_master
    β hβ_pos hβ_17 P hsimp haxial dist hdist_self hdist_tri hdist_plaq
    Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr hCont
    hLF hMG F G L S_G hF hG hL hL_nn hL_sum hG_bd hG_supp hsep
    E_FG E_F E_G hlim_FG hlim_F hlim_G hCorr_eq
  have hlifted := os_spectral_bounds_mono_of_le
    (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
      Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr)
    ψ hMm hbase.2.1 hbase.2.2.1 hbase.2.2.2
  exact ⟨hMm, hlifted.1, hlifted.2.1, hlifted.2.2⟩

end TargetGapMaster

#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.allLinksMassGap_strictAnti
#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.axialMassGap_sub_allLinksMassGap
#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.tendsto_allLinksMassGap_atTop
#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.tendsto_axialMassGap_atTop
#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.os_spectral_bounds_mono_of_le
#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.wilson_4d_allLinks_infVol_os_target_gap_master
#print axioms MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge.wilson_4d_axial_infVol_os_target_gap_master

end MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge
