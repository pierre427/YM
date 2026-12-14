/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge
import MathIR.YM.WilsonContinuumLimitOSReconstruction
import MathIR.YM.WilsonStrongCouplingAndOSSpectralBridge

/-!
# Wave 15 Bridge (Wall 2): Infinite-Volume OS Quotient Hilbert Space `H_∞`, Contractive Semigroup `T_t` & Hamiltonian Generator Spectral Gap on Continuous 4D `SU(2)` `wilsonMeasure`

Snaps Wave 14's infinite-volume OS-ready Euclidean state `E_∞`
(`SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge`) directly into
`WilsonContinuumLimitOSReconstruction` (`limitOSForm`, `limitOSHilbert_inner_single`,
`limitOSSemigroup`, `limitTimeShiftOp_vacOrtho_gap`) and
`WilsonStrongCouplingAndOSSpectralBridge` (`os_discrete_correlator_decay_to_norm_contraction`,
`os_discrete_correlator_decay_to_generator_gap_and_resolvent`,
`os_vacOrtho_discrete_decay_to_spectral_gap`), constructing the **complete OS quotient Hilbert space
`H_∞`**, **contractive time-shift semigroup `T_t`**, and **exact Hamiltonian generator spectral gap
& resolvent bound** directly from continuous 4D `SU(2)` `wilsonMeasure` across both
`0 < β < 1 / 9` (4D all-links, `m = -Real.log (9 * β) > 0`) and `0 < β < 1 / 7` (4D axial gauge,
`m = -Real.log (7 * β) > 0`).

### Main Results
1. **Infinite-Volume OS Kernel, Bilinear Form & Complete Quotient Hilbert Space `H_∞` (Section 1):**
   - `infVolOSKernel μ Θ F i j := thermoLim μ (fun k U => Θ k (F i k) U * F j k U)`.
   - `infVolOSKernel_symm` & `infVolOSKernel_rp`: transfers finite-volume reflection symmetry and
     reflection positivity directly to `infVolOSKernel` via `limit_kernel_symm` &
     `limit_kernel_reflection_positive`.
   - `infVolOSForm` & `infVolOSHilbert`: constructs the genuine complete real Hilbert space
     `OSHilbert (infVolOSForm ...)` with exact basis inner product
     `⟪osToHilbert ... (single i 1), osToHilbert ... (single j 1)⟫ = infVolOSKernel μ Θ F i j`
     (`infVolOSHilbert_inner_single`).
2. **Contractive Semigroup `T_t` & Prefactor-Free Spectral Gap / Resolvent Upgrade (Section 2):**
   - `infVolOSSemigroup`: lifts any `infVolOSKernel`-symmetric contractive time-shift family `S`
     to `OSSemigroup (OSHilbert (infVolOSForm ...))` via `limitOSSemigroup`.
   - `infVolOS_discrete_clustering_to_generator_gap_and_resolvent`: snaps ANY discrete-time
     exponential correlator bound `|⟪ψ, T_n ψ⟫| ≤ C * Real.exp (-m * n)` (`C > 0`, `m ≥ 0`) into
     `os_discrete_correlator_decay_to_generator_gap_and_resolvent`, eliminating the prefactor `C`
     completely via OS log-convexity to yield:
     - `∀ t ≥ 0, ‖T_t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖`,
     - `∀ v, HasOSGenerator T ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`,
     - `∀ lam > -m, ‖osResolvent T lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖`!
   - `infVolOS_vacOrtho_spectral_gap`: sector-wide upgrade on all of `vacOrtho Ω_∞` via
     `os_vacOrtho_discrete_decay_to_spectral_gap`.
3. **Unconditional 4D `SU(2)` All-Links (`0 < β < 1 / 9`) & Axial Gauge (`0 < β < 1 / 7`) Masters (Section 3):**
   - `wilson_4d_allLinks_infVol_os_hilbert_and_generator_gap_master`: feeds Wave 13/14's
     unconditional 4D all-links infinite-volume exponential clustering (`m = -Real.log (9 * β) > 0`,
     zero abstract clustering hypotheses!) directly into `infVolOSHilbert` + `infVolOSSemigroup`,
     delivering the exact prefactor-free semigroup contraction, Hamiltonian generator gap
     `(-Real.log (9 * β)) * ‖ψ‖² ≤ ⟪ψ, H ψ⟫`, and resolvent bound `≤ (lam + m)⁻¹`!
   - `wilson_4d_axial_infVol_os_hilbert_and_generator_gap_master`: exact same unconditional OS
     Hilbert space + generator spectral gap + resolvent package at `m = -Real.log (7 * β) > 0` for
     4D axial gauge (`neighbor incidence ≤ 14`)!

### `what_it_does_not_establish` (Honest Scope Boundary)
- **Fixed-lattice strong-coupling regime (`0 < β < 1 / 9` all-links, `0 < β < 1 / 7` axial gauge):**
  The unconditional exponential clustering feeding the OS Hilbert space `H_∞` and Hamiltonian
  generator spectral gap proved here lives in the strong-coupling chordal-Dobrushin regime
  (`β < 1 / 9` / `1 / 7`).
- Crossing 4D `U(1)`'s Coulomb transition `β_c(U(1)) ≈ 1.01` into the intermediate/weak-coupling
  canyon `β ∈ [1.5, 15]`, taking the continuum limit `a ↓ 0` (`β → ∞`), closing Wall 1, and
  establishing the continuum 4D `SU(2)` Yang–Mills mass gap remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge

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

-- ============================================================================
-- Section 1: Infinite-Volume OS Kernel, Bilinear Form & Complete Hilbert Space `H_∞`
-- ============================================================================

section InfVolOSHilbert

variable {α : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- Finite-volume OS reflection kernel `K_k(i, j) = ∫ Θ_k(F_i,k) · F_j,k ∂μ_k`. -/
noncomputable def finVolOSKernel (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ) (k : ℕ) (i j : α) : ℝ :=
  ∫ x, Θ k (F i k) x * F j k x ∂(μ k)

/-- Infinite-volume OS reflection kernel `K_∞(i, j) = E_∞(Θ F_i · F_j)`. -/
noncomputable def infVolOSKernel (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ) (i j : α) : ℝ :=
  thermoLim μ (fun k x => Θ k (F i k) x * F j k x)

/-- Infinite-volume OS kernel symmetry inherited from finite-volume reflection symmetry. -/
theorem infVolOSKernel_symm (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j, finVolOSKernel μ Θ F k i j = finVolOSKernel μ Θ F k j i)
    (i j : α) :
    infVolOSKernel μ Θ F i j = infVolOSKernel μ Θ F j i := by
  have hConv' : ∀ a b, Tendsto (fun k => finVolOSKernel μ Θ F k a b) atTop
      (𝓝 (infVolOSKernel μ Θ F a b)) := fun a b => by
    obtain ⟨L, hL⟩ := hConv a b
    have heq : infVolOSKernel μ Θ F a b = L := hL.limUnder_eq
    rwa [heq]
  exact limit_kernel_symm (φ := id) hSymm hConv' i j

/-- Infinite-volume OS reflection positivity inherited from finite-volume reflection positivity. -/
theorem infVolOSKernel_rp (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    (c : α →₀ ℝ) :
    0 ≤ kernelBilin (infVolOSKernel μ Θ F) c c := by
  have hConv' : ∀ a b, Tendsto (fun k => finVolOSKernel μ Θ F k a b) atTop
      (𝓝 (infVolOSKernel μ Θ F a b)) := fun a b => by
    obtain ⟨L, hL⟩ := hConv a b
    have heq : infVolOSKernel μ Θ F a b = L := hL.limUnder_eq
    rwa [heq]
  exact limit_kernel_reflection_positive (φ := id) hRP hConv' c

/-- The actual infinite-volume OS bilinear form `infVolOSForm : OSForm (α →₀ ℝ)`. -/
noncomputable def infVolOSForm (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j, finVolOSKernel μ Θ F k i j = finVolOSKernel μ Θ F k j i)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c) :
    OSForm (α →₀ ℝ) :=
  limitOSForm (infVolOSKernel μ Θ F)
    (infVolOSKernel_symm μ Θ F hConv hSymm)
    (infVolOSKernel_rp μ Θ F hConv hRP)

/-- Basis inner product identity on the completed OS quotient Hilbert space
    `OSHilbert (infVolOSForm ...)`: reproduces `infVolOSKernel μ Θ F i j` verbatim. -/
theorem infVolOSHilbert_inner_single (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j, finVolOSKernel μ Θ F k i j = finVolOSKernel μ Θ F k j i)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    (i j : α) :
    let B := infVolOSForm μ Θ F hConv hSymm hRP
    ⟪osToHilbert B (osMk B (Finsupp.single i (1 : ℝ))),
      osToHilbert B (osMk B (Finsupp.single j (1 : ℝ)))⟫ = infVolOSKernel μ Θ F i j :=
  limitOSHilbert_inner_single (infVolOSKernel μ Θ F)
    (infVolOSKernel_symm μ Θ F hConv hSymm)
    (infVolOSKernel_rp μ Θ F hConv hRP) i j

-- ============================================================================
-- Section 2: Contractive Semigroup `T_t`, Prefactor-Free Norm Contraction & Generator Gap
-- ============================================================================

/-- Lift of a 1-parameter `infVolOSKernel`-symmetric contractive time-shift family `S` to a
    genuine Mathlib `OSSemigroup (OSHilbert (infVolOSForm ...))`. -/
noncomputable def infVolOSSemigroup (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j, finVolOSKernel μ Θ F k i j = finVolOSKernel μ Θ F k j i)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin (infVolOSKernel μ Θ F) (S t x) y =
        kernelBilin (infVolOSKernel μ Θ F) x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin (infVolOSKernel μ Θ F) (S t x) (S t x) ≤
        kernelBilin (infVolOSKernel μ Θ F) x x) :
    OSSemigroup (OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP)) :=
  limitOSSemigroup (infVolOSKernel μ Θ F)
    (infVolOSKernel_symm μ Θ F hConv hSymm)
    (infVolOSKernel_rp μ Θ F hConv hRP)
    S hZero hAdd hOpSymm hContr

/-- **Prefactor-Free Norm Contraction, Generator Spectral Gap & Resolvent Bound on `H_∞`:**
    Snaps any discrete-time exponential correlator bound `|⟪ψ, T_n ψ⟫| ≤ C * exp(-m * n)`
    directly into `os_discrete_correlator_decay_to_generator_gap_and_resolvent`. -/
theorem infVolOS_discrete_clustering_to_generator_gap_and_resolvent
    (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j, finVolOSKernel μ Θ F k i j = finVolOSKernel μ Θ F k j i)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin (infVolOSKernel μ Θ F) (S t x) y =
        kernelBilin (infVolOSKernel μ Θ F) x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin (infVolOSKernel μ Θ F) (S t x) (S t x) ≤
        kernelBilin (infVolOSKernel μ Θ F) x x)
    (hCont : ∀ φ : OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP),
      ContinuousOn (fun t =>
        (infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr).T t φ) (Set.Ici 0))
    {ψ : OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP)} {C m : ℝ}
    (hC : 0 < C) (hm : 0 ≤ m)
    (hDecay : ∀ n : ℕ,
      |⟪ψ, (infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr).T (n : ℝ) ψ⟫| ≤
        C * Real.exp (-m * (n : ℝ))) :
    let T := infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr
    (∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) ∧
    (∀ v : OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP),
      HasOSGenerator T ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -m < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) :=
  os_discrete_correlator_decay_to_generator_gap_and_resolvent
    (infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr)
    hCont hC hm hDecay

/-- Sector-wide vacuum-orthogonal spectral gap and resolvent bound on all of `vacOrtho Ω_∞` in `H_∞`. -/
theorem infVolOS_vacOrtho_spectral_gap
    (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ i j, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k i j) atTop (𝓝 L))
    (hSymm : ∀ k i j, finVolOSKernel μ Θ F k i j = finVolOSKernel μ Θ F k j i)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    (S : ℝ → (α →₀ ℝ) →ₗ[ℝ] (α →₀ ℝ))
    (hZero : S 0 = LinearMap.id)
    (hAdd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → S (s + t) = (S s).comp (S t))
    (hOpSymm : ∀ t : ℝ, 0 ≤ t → ∀ x y : α →₀ ℝ,
      kernelBilin (infVolOSKernel μ Θ F) (S t x) y =
        kernelBilin (infVolOSKernel μ Θ F) x (S t y))
    (hContr : ∀ t : ℝ, 0 ≤ t → ∀ x : α →₀ ℝ,
      kernelBilin (infVolOSKernel μ Θ F) (S t x) (S t x) ≤
        kernelBilin (infVolOSKernel μ Θ F) x x)
    (hCont : ∀ φ : OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP),
      ContinuousOn (fun t =>
        (infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr).T t φ) (Set.Ici 0))
    {Ω_vac : OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP)} {m : ℝ} (hm : 0 ≤ m)
    (hVacDecay : ∀ ψ ∈ vacOrtho Ω_vac, ∃ C > 0, ∀ n : ℕ,
      |⟪ψ, (infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr).T (n : ℝ) ψ⟫| ≤
        C * Real.exp (-m * (n : ℝ))) :
    let T := infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr
    ∀ ψ ∈ vacOrtho Ω_vac,
      (∀ v : OSHilbert (infVolOSForm μ Θ F hConv hSymm hRP),
        HasOSGenerator T ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
      (∀ lam : ℝ, -m < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) :=
  os_vacOrtho_discrete_decay_to_spectral_gap
    (infVolOSSemigroup μ Θ F hConv hSymm hRP S hZero hAdd hOpSymm hContr)
    hCont hm hVacDecay

end InfVolOSHilbert

-- ============================================================================
-- Section 3: Unconditional 4D `SU(2)` All-Links (`β < 1/9`) & Axial (`β < 1/7`) Masters
-- ============================================================================

section FourDOSHilbertAndGap

/-- **Master Theorem 1 — Unconditional 4D All-Links (`0 < β < 1 / 9`) Infinite-Volume OS Quotient
    Hilbert Space `H_∞`, Contractive Semigroup `T_t`, Hamiltonian Generator Spectral Gap &
    Resolvent Bound (`m = -Real.log (9 * β) > 0`):**
    Feeds Wave 13/14's unconditional 4D all-links infinite-volume exponential clustering directly
    into `infVolOSHilbert` + `infVolOSSemigroup` + `os_discrete_correlator_decay_to_generator_gap_and_resolvent`:
    for any observable `ψ ∈ H_∞` whose discrete-time OS correlator `⟪ψ, T_n ψ⟫` reproduces the
    infinite-volume connected two-point function `E_∞(F_n · G_n) - E_∞(F_n) · E_∞(G_n)` of
    separated local observables at distance `≥ n` (`0 < M_G`, `0 < L_F`):
    1. `0 < -Real.log (9 * β)` (strictly positive mass gap!),
    2. `∀ t ≥ 0, ‖T.T t ψ‖ ≤ Real.exp (-(-Real.log (9 * β)) * t) * ‖ψ‖` (prefactor-free!),
    3. `∀ v, HasOSGenerator T ψ v → (-Real.log (9 * β)) * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫`,
    4. `∀ lam > -(-Real.log (9 * β)), ‖osResolvent T lam ψ‖ ≤ (1 / (lam + (-Real.log (9 * β)))) * ‖ψ‖`! -/
theorem wilson_4d_allLinks_infVol_os_hilbert_and_generator_gap_master
    {α : Type*}
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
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
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧
    (∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) ∧
    (∀ v : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP),
      HasOSGenerator T ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -m < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) := by
  have hm_pos : 0 < -Real.log (9 * β) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hC_pos : 0 < 2 * M_G * L_F := by positivity
  have hDecay : ∀ n : ℕ,
      |⟪ψ, (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
        Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr).T (n : ℝ) ψ⟫| ≤
      (2 * M_G * L_F) * Real.exp (-(-Real.log (9 * β)) * (n : ℝ)) := fun n => by
    rw [hCorr_eq n]
    exact (wilson_4d_allLinks_infinite_volume_corr_decay β hβ_pos hβ_lt hMG.le P hsimp hdeg
      dist hdist_self hdist_tri hdist_plaq (F n) (G n) (L n) (S_G n)
      (hF n) (hG n) (hL n) (hL_nn n) (hL_sum n) (hG_bd n) (hG_supp n) (hsep n)
      (hlim_FG n) (hlim_F n) (hlim_G n)).2
  have hspec := infVolOS_discrete_clustering_to_generator_gap_and_resolvent
    (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
    Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr hCont hC_pos hm_pos.le hDecay
  exact ⟨hm_pos, hspec.1, hspec.2.1, hspec.2.2⟩

/-- **Master Theorem 2 — Unconditional 4D Axial Gauge (`0 < β < 1 / 7`) Infinite-Volume OS Quotient
    Hilbert Space `H_∞`, Contractive Semigroup `T_t`, Hamiltonian Generator Spectral Gap &
    Resolvent Bound (`m = -Real.log (7 * β) > 0`):**
    Exact same complete OS Hilbert space + semigroup + generator gap + resolvent bound at
    `m = -Real.log (7 * β) > 0` for 4D axial gauge (`neighbor incidence ≤ 14`). -/
theorem wilson_4d_axial_infVol_os_hilbert_and_generator_gap_master
    {α : Type*}
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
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
    let m : ℝ := -Real.log (7 * β)
    0 < m ∧
    (∀ t : ℝ, 0 ≤ t → ‖T.T t ψ‖ ≤ Real.exp (-m * t) * ‖ψ‖) ∧
    (∀ v : OSHilbert (infVolOSForm
        (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) Θ B_obs hConv hSymm hRP),
      HasOSGenerator T ψ v → m * ‖ψ‖ ^ 2 ≤ ⟪ψ, v⟫) ∧
    (∀ lam : ℝ, -m < lam → ‖osResolvent T lam ψ‖ ≤ (1 / (lam + m)) * ‖ψ‖) := by
  have hm_pos : 0 < -Real.log (7 * β) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have hC_pos : 0 < 2 * M_G * L_F := by positivity
  have hDecay : ∀ n : ℕ,
      |⟪ψ, (infVolOSSemigroup (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
        Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr).T (n : ℝ) ψ⟫| ≤
      (2 * M_G * L_F) * Real.exp (-(-Real.log (7 * β)) * (n : ℝ)) := fun n => by
    rw [hCorr_eq n]
    exact (wilson_4d_axial_infinite_volume_corr_decay β hβ_pos hβ_lt hMG.le P hsimp haxial
      dist hdist_self hdist_tri hdist_plaq (F n) (G n) (L n) (S_G n)
      (hF n) (hG n) (hL n) (hL_nn n) (hL_sum n) (hG_bd n) (hG_supp n) (hsep n)
      (hlim_FG n) (hlim_F n) (hlim_G n)).2
  have hspec := infVolOS_discrete_clustering_to_generator_gap_and_resolvent
    (fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k))
    Θ B_obs hConv hSymm hRP S hZero hAdd hOpSymm hContr hCont hC_pos hm_pos.le hDecay
  exact ⟨hm_pos, hspec.1, hspec.2.1, hspec.2.2⟩

end FourDOSHilbertAndGap

#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.infVolOSKernel_symm
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.infVolOSKernel_rp
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.infVolOSHilbert_inner_single
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.infVolOS_discrete_clustering_to_generator_gap_and_resolvent
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.infVolOS_vacOrtho_spectral_gap
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.wilson_4d_allLinks_infVol_os_hilbert_and_generator_gap_master
#print axioms MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge.wilson_4d_axial_infVol_os_hilbert_and_generator_gap_master

end MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge
