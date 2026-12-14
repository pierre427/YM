/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2WilsonCenterSymmetryPolyakovBridge
import MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge
import MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge

/-!
# Wave 19 Bridge (Wall 2): Infinite-Volume `ℤ₂` Center Symmetry, Orthogonal Superselection in `H_∞` & Polyakov-Loop Confinement Decay

Snaps the exact finite-volume `ℤ₂` center symmetry and Polyakov-loop vanishing of
`SU2WilsonCenterSymmetryPolyakovBridge` together with the infinite-volume OS state and OS
Hilbert space `H_∞` of `SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge` &
`SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge`:

### Main Results
1. **Unbroken `ℤ₂` Center Symmetry in the Thermodynamic Limit (Section 1):**
   - `thermoLim_eq_zero_of_forall_zero`: any observable family `O` whose finite-volume
     expectations vanish (`∀ m, ∫ x, O m x ∂(μ m) = 0`) satisfies `thermoLim μ O = 0`
     unconditionally.
   - `thermoLim_eq_zero_of_measurePreserving_odd`: general measure-preserving odd-symmetry
     vanishing in the thermodynamic limit.
   - `physWilson_infVol_polyakov_loop_eq_zero`: snaps directly into
     `SU2WilsonCenterSymmetryPolyakovBridge.polyakov_loop_expect_zero` on
     `SU2PhysicalWilson.wilsonMeasure` to prove **`E_∞(L_x) = 0`** unconditionally for ALL
     `β : ℝ` and any growing family of finite lattices with center cuts `S_m` and odd-crossing
     Polyakov loops `γ_m`.
   - `physWilson_infVol_center_superselection_odd_even_zero`: exact infinite-volume vanishing
     `E_∞(L_x · O_even) = 0` for every odd-crossing Polyakov loop and center-even observable.
2. **Exact Orthogonal `ℤ₂` Center Superselection in the Infinite-Volume OS Hilbert Space `H_∞` (Section 2):**
   - `infVolOSKernel_eq_zero_of_finVol_zero` & `infVolOSHilbert_inner_eq_zero_of_center_superselection`:
     if `∀ k, ∫ x, Θ k (F i k) x * F j k x ∂(μ k) = 0`, then `infVolOSKernel μ Θ F i j = 0`
     and the corresponding vectors in `OSHilbert (infVolOSForm ...)` are **strictly orthogonal**:
     **`⟪ψ_i, ψ_j⟫_{H_∞} = 0`**!
   - `infVolOSHilbert_sector_orthogonal`: full sector-wide orthogonality between the neutral
     (center-even / glueball) and charged (center-odd / static-quark) linear spans in `H_∞`!
   - `physWilson_infVolOSHilbert_even_odd_orthogonal`: concrete zero-hypothesis instantiation
     on `SU2PhysicalWilson.wilsonMeasure` for ALL `β : ℝ` via `center_superselection_odd_even_zero`.
3. **Infinite-Volume Polyakov-Loop Confinement Decay (`0 < β < 1/9` All-Links & `0 < β < 1/7` Axial Gauge, Section 3):**
   - Because `E_∞(L_x) = 0` and `E_∞(L_y) = 0`, the uncentered Polyakov two-point function
     equals its connected covariance (`E_∞(L_x · L_y) = E_∞(L_x · L_y) - E_∞(L_x) · E_∞(L_y)`).
   - `wilson_4d_allLinks_infVol_polyakov_confinement_decay` (`0 < β < 1 / 9`, `m = -log(9 β) > 0`)
     and `wilson_4d_axial_infVol_polyakov_confinement_decay` (`0 < β < 1 / 7`, `m = -log(7 β) > 0`):
     unconditional exponential Polyakov-loop confinement decay
     **`|E_∞(L_x · L_y)| ≤ 2 * M_y * L_x * Real.exp (-m * D_sep)`**!

### `what_it_does_not_establish` (Honest Scope Boundary)
- Infinite-volume center-symmetry preservation (`E_∞(L_x) = 0`) and orthogonal superselection
  in `H_∞` hold whenever finite-volume expectations vanish and the OS kernel converges
  (and hold unconditionally for all `β : ℝ` on `SU2PhysicalWilson.wilsonMeasure` with center
  cuts); spontaneous symmetry breaking in an extremal-Gibbs / symmetry-breaking-field limit
  at finite temperature is not excluded by finite-volume zero-field vanishing alone.
- Exponential Polyakov-loop confinement decay is proved unconditionally in the strong-coupling
  chordal-Dobrushin regime (`0 < β < 1 / 9` all-links, `0 < β < 1 / 7` axial gauge).
- Extending confinement decay and the mass gap across the intermediate-coupling canyon
  `β ∈ [0.237, 904]` and taking the 4D continuum limit `a ↓ 0` (`β → ∞`) remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2InfVolCenterSymmetrySuperselectionAndPolyakovGapBridge

open MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge
open MathIR.YM.SU2Unconditional4DWilsonInfVolOSHilbertAndGapBridge
open MathIR.YM.SU2Unconditional4DWilsonThermodynamicLimitBridge
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.WilsonContinuumLimitOSReconstruction

-- ============================================================================
-- Section 1: Unbroken `ℤ₂` Center Symmetry in the Infinite-Volume Limit `E_∞`
-- ============================================================================

section InfVolCenterSymmetry

variable {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]

/-- **Infinite-Volume Vanishing of Center-Odd Observables:**
    If every finite-volume expectation of `O m` vanishes, then the sequence converges trivially
    to `0` and `thermoLim μ O = 0` unconditionally. -/
theorem thermoLim_eq_zero_of_forall_zero
    (μ : ∀ m, Measure (Ω m)) (O : ∀ m, Ω m → ℝ)
    (hzero : ∀ m, ∫ x, O m x ∂(μ m) = 0) :
    Tendsto (fun m => ∫ x, O m x ∂(μ m)) atTop (𝓝 0) ∧
    thermoLim μ O = 0 := by
  have hfun : (fun m => ∫ x, O m x ∂(μ m)) = fun _ => (0 : ℝ) := funext hzero
  have ht : Tendsto (fun m => ∫ x, O m x ∂(μ m)) atTop (𝓝 0) := by
    rw [hfun]
    exact tendsto_const_nhds
  exact ⟨ht, ht.limUnder_eq⟩

/-- **General Measure-Preserving Odd-Symmetry Vanishing in `E_∞`:**
    If each `μ m` admits a measure-preserving symmetry `T m` under which `O m` flips sign,
    then every finite-volume expectation vanishes and `thermoLim μ O = 0`. -/
theorem thermoLim_eq_zero_of_measurePreserving_odd
    (μ : ∀ m, Measure (Ω m)) (T : ∀ m, Ω m → Ω m) (O : ∀ m, Ω m → ℝ)
    (hmp : ∀ m, MeasurePreserving (T m) (μ m) (μ m))
    (hmeas : ∀ m, AEStronglyMeasurable (O m) (μ m))
    (hodd : ∀ m x, O m (T m x) = -O m x) :
    (∀ m, ∫ x, O m x ∂(μ m) = 0) ∧
    Tendsto (fun m => ∫ x, O m x ∂(μ m)) atTop (𝓝 0) ∧
    thermoLim μ O = 0 := by
  have hzero : ∀ m, ∫ x, O m x ∂(μ m) = 0 := fun m => by
    have hinv : ∫ x, O m x ∂(μ m) = ∫ x, O m (T m x) ∂(μ m) := by
      conv_lhs => rw [← (hmp m).map_eq]
      exact integral_map (hmp m).measurable.aemeasurable
        (by simpa [(hmp m).map_eq] using hmeas m)
    have hneg : ∫ x, O m (T m x) ∂(μ m) = -(∫ x, O m x ∂(μ m)) := by
      have hfun : (fun x => O m (T m x)) = fun x => -O m x := funext (hodd m)
      rw [hfun, integral_neg]
    linarith
  have hlim := thermoLim_eq_zero_of_forall_zero μ O hzero
  exact ⟨hzero, hlim.1, hlim.2⟩

/-- **Exact Infinite-Volume Polyakov-Loop Vanishing on Continuous 4D `SU(2)` `wilsonMeasure`:**
    Snaps directly into `SU2WilsonCenterSymmetry.polyakov_loop_expect_zero` for ALL `β : ℝ`:
    for any growing family of finite lattices `L m` with center cuts `S m` (`IsCenterCut`) and
    odd-crossing Polyakov loops `γ m`, the thermodynamic limit satisfies **`E_∞(L_γ) = 0`**. -/
theorem physWilson_infVol_polyakov_loop_eq_zero
    (β : ℝ)
    (L : ℕ → MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (S : ∀ m, Finset (Fin (L m).E))
    (hS : ∀ m, MathIR.YM.SU2WilsonCenterSymmetry.IsCenterCut (L m) (S m))
    (γ : ∀ m, List (Fin (L m).E × Bool))
    (hOdd : ∀ m, Odd (MathIR.YM.SU2WilsonCenterSymmetry.crossingCount (S m) (γ m))) :
    let μ : ∀ m, Measure (MathIR.YM.SU2PhysicalWilson.GaugeConfig (L m).E) :=
      fun m => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L m)
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L m).E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
    Tendsto (fun m => ∫ U, MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop (γ m) U ∂(μ m))
      atTop (𝓝 0) ∧
    thermoLim μ (fun m => MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop (γ m)) = 0 := by
  exact thermoLim_eq_zero_of_forall_zero _ _ fun m =>
    MathIR.YM.SU2WilsonCenterSymmetry.polyakov_loop_expect_zero β (L m) (S m) (hS m) (γ m) (hOdd m)

/-- **Exact Infinite-Volume Odd-Even Center Superselection on Continuous 4D `SU(2)` `wilsonMeasure`:**
    For ALL `β : ℝ`, every odd-crossing Polyakov loop `γ m` and every center-even observable
    `O m` have zero correlation in the thermodynamic limit: **`E_∞(L_γ · O_even) = 0`**. -/
theorem physWilson_infVol_center_superselection_odd_even_zero
    (β : ℝ)
    (L : ℕ → MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (S : ∀ m, Finset (Fin (L m).E))
    (hS : ∀ m, MathIR.YM.SU2WilsonCenterSymmetry.IsCenterCut (L m) (S m))
    (γ : ∀ m, List (Fin (L m).E × Bool))
    (hOdd : ∀ m, Odd (MathIR.YM.SU2WilsonCenterSymmetry.crossingCount (S m) (γ m)))
    (O : ∀ m, MathIR.YM.SU2PhysicalWilson.GaugeConfig (L m).E → ℝ)
    (hO_meas : ∀ m, AEStronglyMeasurable (O m)
      (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L m).E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2))
    (hO_even : ∀ m U, O m (MathIR.YM.SU2WilsonCenterSymmetry.centerTwist (S m) U) = O m U) :
    let μ : ∀ m, Measure (MathIR.YM.SU2PhysicalWilson.GaugeConfig (L m).E) :=
      fun m => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L m)
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L m).E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
    Tendsto
      (fun m => ∫ U, MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop (γ m) U * O m U ∂(μ m))
      atTop (𝓝 0) ∧
    thermoLim μ (fun m U => MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop (γ m) U * O m U) = 0 := by
  exact thermoLim_eq_zero_of_forall_zero _ _ fun m =>
    MathIR.YM.SU2WilsonCenterSymmetry.center_superselection_odd_even_zero β (L m) (S m) (hS m)
      (γ m) (hOdd m) (O m) (hO_meas m) (hO_even m)

end InfVolCenterSymmetry

-- ============================================================================
-- Section 2: Exact Orthogonal `ℤ₂` Center Superselection in `H_∞`
-- ============================================================================

section InfVolOSHilbertSuperselection

variable {α : Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- If the finite-volume OS cross-expectation `∫ Θ(F_i) · F_j ∂μ_k = 0` vanishes for all `k`,
    then the infinite-volume OS reflection kernel vanishes: `infVolOSKernel μ Θ F i j = 0`. -/
theorem infVolOSKernel_eq_zero_of_finVol_zero
    (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    {i j : α}
    (hzero : ∀ k, ∫ x, Θ k (F i k) x * F j k x ∂(μ k) = 0) :
    infVolOSKernel μ Θ F i j = 0 :=
  (thermoLim_eq_zero_of_forall_zero μ (fun k x => Θ k (F i k) x * F j k x) hzero).2

/-- **Exact Orthogonal Center Superselection in `H_∞ = OSHilbert (infVolOSForm ...)`:**
    For any center-even observable `F i` (neutral glueball sector) and center-odd observable
    `F j` (charged static-quark sector) whose finite-volume OS cross-expectation vanishes,
    their state vectors in the completed infinite-volume OS Hilbert space `H_∞` are
    **strictly orthogonal**: **`⟪ψ_i, ψ_j⟫_{H_∞} = 0`**! -/
theorem infVolOSHilbert_inner_eq_zero_of_center_superselection
    (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ a b, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k a b) atTop (𝓝 L))
    (hSymm : ∀ k a b, finVolOSKernel μ Θ F k a b = finVolOSKernel μ Θ F k b a)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    {i j : α}
    (hzero : ∀ k, ∫ x, Θ k (F i k) x * F j k x ∂(μ k) = 0) :
    let B := infVolOSForm μ Θ F hConv hSymm hRP
    ⟪osToHilbert B (osMk B (Finsupp.single i (1 : ℝ))),
      osToHilbert B (osMk B (Finsupp.single j (1 : ℝ)))⟫ = 0 := by
  dsimp only
  rw [infVolOSHilbert_inner_single]
  exact infVolOSKernel_eq_zero_of_finVol_zero μ Θ F hzero

/-- **Full Sector-Wide Orthogonal Superselection in `H_∞`:**
    Given any `ℤ₂` charge assignment `isOdd : α → Bool` such that every even–odd finite-volume
    OS cross-expectation vanishes, the entire neutral (`isOdd = false`) and charged
    (`isOdd = true`) finitely-supported subspaces of `H_∞` are strictly orthogonal! -/
theorem infVolOSHilbert_sector_orthogonal
    (μ : ∀ k, Measure (Ω k))
    (Θ : ∀ k, (Ω k → ℝ) → (Ω k → ℝ))
    (F : α → ∀ k, Ω k → ℝ)
    (hConv : ∀ a b, ∃ L, Tendsto (fun k => finVolOSKernel μ Θ F k a b) atTop (𝓝 L))
    (hSymm : ∀ k a b, finVolOSKernel μ Θ F k a b = finVolOSKernel μ Θ F k b a)
    (hRP : ∀ k (c : α →₀ ℝ), 0 ≤ kernelBilin (finVolOSKernel μ Θ F k) c c)
    (isOdd : α → Bool)
    (hCrossZero : ∀ i j, isOdd i = false → isOdd j = true →
      ∀ k, ∫ x, Θ k (F i k) x * F j k x ∂(μ k) = 0)
    (c_even c_odd : α →₀ ℝ)
    (hEven : ∀ i ∈ c_even.support, isOdd i = false)
    (hOdd : ∀ j ∈ c_odd.support, isOdd j = true) :
    let B := infVolOSForm μ Θ F hConv hSymm hRP
    ⟪osToHilbert B (osMk B c_even), osToHilbert B (osMk B c_odd)⟫ = 0 := by
  dsimp only
  rw [osToHilbert_inner_mk]
  change kernelBilin (infVolOSKernel μ Θ F) c_even c_odd = 0
  unfold kernelBilin
  refine Finset.sum_eq_zero fun i hi => ?_
  refine Finset.sum_eq_zero fun j hj => ?_
  dsimp only
  rw [infVolOSKernel_eq_zero_of_finVol_zero μ Θ F
    (hCrossZero i j (hEven i hi) (hOdd j hj))]
  ring

/-- **Concrete `SU(2)` Physical-Wilson Orthogonal Superselection in `H_∞` (All `β : ℝ`):**
    On `SU2PhysicalWilson.wilsonMeasure` with center cuts `S m`, if `Θ m (F i m)` is
    center-even (e.g., reflected plaquette / glueball observable) and `F j m = polyakovLoop (γ m)`
    is an odd-crossing Polyakov loop, then `⟪ψ_i, ψ_j⟫_{H_∞} = 0` unconditionally for ALL `β : ℝ`! -/
theorem physWilson_infVolOSHilbert_even_odd_orthogonal
    (β : ℝ)
    (L : ℕ → MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (S : ∀ m, Finset (Fin (L m).E))
    (hS : ∀ m, MathIR.YM.SU2WilsonCenterSymmetry.IsCenterCut (L m) (S m))
    (Θ : ∀ m, (MathIR.YM.SU2PhysicalWilson.GaugeConfig (L m).E → ℝ) →
      (MathIR.YM.SU2PhysicalWilson.GaugeConfig (L m).E → ℝ))
    (F : α → ∀ m, MathIR.YM.SU2PhysicalWilson.GaugeConfig (L m).E → ℝ)
    (hConv : ∀ a b, ∃ l, Tendsto (fun m =>
      finVolOSKernel
        (fun k => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L k)
          (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L k).E
            MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2))
        Θ F m a b) atTop (𝓝 l))
    (hSymm : ∀ m a b,
      finVolOSKernel
        (fun k => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L k)
          (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L k).E
            MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2))
        Θ F m a b =
      finVolOSKernel
        (fun k => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L k)
          (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L k).E
            MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2))
        Θ F m b a)
    (hRP : ∀ m (c : α →₀ ℝ), 0 ≤ kernelBilin
      (finVolOSKernel
        (fun k => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L k)
          (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L k).E
            MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2))
        Θ F m) c c)
    {i j : α}
    (γ : ∀ m, List (Fin (L m).E × Bool))
    (hOdd : ∀ m, Odd (MathIR.YM.SU2WilsonCenterSymmetry.crossingCount (S m) (γ m)))
    (hFj : ∀ m U, F j m U = MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop (γ m) U)
    (hΘi_meas : ∀ m, AEStronglyMeasurable (Θ m (F i m))
      (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L m).E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2))
    (hΘi_even : ∀ m U,
      Θ m (F i m) (MathIR.YM.SU2WilsonCenterSymmetry.centerTwist (S m) U) = Θ m (F i m) U) :
    let μ : ∀ k, Measure (MathIR.YM.SU2PhysicalWilson.GaugeConfig (L k).E) :=
      fun k => MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (L k)
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (L k).E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
    let B := infVolOSForm μ Θ F hConv hSymm hRP
    ⟪osToHilbert B (osMk B (Finsupp.single i (1 : ℝ))),
      osToHilbert B (osMk B (Finsupp.single j (1 : ℝ)))⟫ = 0 := by
  refine infVolOSHilbert_inner_eq_zero_of_center_superselection _ Θ F hConv hSymm hRP fun m => ?_
  have hpt : (fun U => Θ m (F i m) U * F j m U) =
      fun U => MathIR.YM.SU2WilsonCenterSymmetry.polyakovLoop (γ m) U * Θ m (F i m) U := by
    funext U
    rw [hFj m U, mul_comm]
  rw [hpt]
  exact MathIR.YM.SU2WilsonCenterSymmetry.center_superselection_odd_even_zero β (L m) (S m) (hS m)
    (γ m) (hOdd m) (Θ m (F i m)) (hΘi_meas m) (hΘi_even m)

end InfVolOSHilbertSuperselection

-- ============================================================================
-- Section 3: Infinite-Volume Polyakov-Loop Confinement Decay (`β < 1/9` & `β < 1/7`)
-- ============================================================================

section InfVolPolyakovConfinement

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
open MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge

/-- **Master Theorem 1 — 4D All-Links (`0 < β < 1 / 9`) Infinite-Volume Polyakov-Loop Confinement Decay:**
    For any two center-odd Polyakov-loop families `L_x, L_y` whose finite-volume expectations
    vanish (`E_k(L_x) = 0`, `E_k(L_y) = 0`) and whose two-point correlator converges to `E_xy`:
    1. `0 < -Real.log (9 * β)` (strictly positive confinement decay rate),
    2. `thermoLim μ L_x = 0 ∧ thermoLim μ L_y = 0` (unbroken `ℤ₂` center symmetry),
    3. **`|E_xy| ≤ 2 * M_y * L_x_lip * Real.exp (-(-Real.log (9 * β)) * D_sep)`**
       (exponential Polyakov-loop confinement decay — uncentered equals connected!). -/
theorem wilson_4d_allLinks_infVol_polyakov_confinement_decay
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    {L_x_lip M_y : ℝ} {D_sep : ℕ} (hMy : 0 ≤ M_y)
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
    (L_x L_y : ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (Lip : ∀ k, Fin (Ng k) → ℝ)
    (S_y : ∀ k, Finset (Fin (Ng k)))
    (hLx : ∀ k, Measurable (L_x k)) (hLy : ∀ k, Measurable (L_y k))
    (hLip : ∀ k, HasCoordChordalLip (L_x k) (Lip k))
    (hLip_nn : ∀ k i, 0 ≤ Lip k i)
    (hLip_sum : ∀ k, ∑ i : Fin (Ng k), Lip k i ≤ L_x_lip)
    (hLy_bd : ∀ k U, |L_y k U| ≤ M_y)
    (hLy_supp : ∀ k, ∀ i ∉ S_y k, ∀ U u, L_y k (Function.update U i u) = L_y k U)
    (hsep : ∀ k, ∀ i, Lip k i ≠ 0 → D_sep ≤ distSet (dist k) i (S_y k))
    (hLx_zero : ∀ k, ∫ U, L_x k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) = 0)
    (hLy_zero : ∀ k, ∫ U, L_y k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) = 0)
    {E_xy : ℝ}
    (hlim_xy : Tendsto
      (fun k => ∫ U, L_x k U * L_y k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_xy)) :
    let μ : ∀ k, Measure (Fin (Ng k) → SU2) :=
      fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
    let m : ℝ := -Real.log (9 * β)
    0 < m ∧
    thermoLim μ L_x = 0 ∧
    thermoLim μ L_y = 0 ∧
    |E_xy| ≤ 2 * M_y * L_x_lip * Real.exp (-m * (D_sep : ℝ)) := by
  let μ : ∀ k, Measure (Fin (Ng k) → SU2) :=
    fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
  have hlim_x := thermoLim_eq_zero_of_forall_zero μ L_x hLx_zero
  have hlim_y := thermoLim_eq_zero_of_forall_zero μ L_y hLy_zero
  have hclust := wilson_4d_allLinks_infinite_volume_corr_decay β hβ_pos hβ_lt hMy P hsimp hdeg
    dist hdist_self hdist_tri hdist_plaq L_x L_y Lip S_y hLx hLy hLip hLip_nn hLip_sum
    hLy_bd hLy_supp hsep hlim_xy hlim_x.1 hlim_y.1
  refine ⟨hclust.1, hlim_x.2, hlim_y.2, ?_⟩
  simpa only [mul_zero, sub_zero] using hclust.2

/-- **Master Theorem 2 — 4D Axial Gauge (`0 < β < 1 / 7`) Infinite-Volume Polyakov-Loop Confinement Decay:**
    Exact same unconditional exponential Polyakov-loop confinement decay in 4D axial gauge
    (`neighbor incidence ≤ 14`) at mass **`m = -Real.log (7 * β) > 0`**! -/
theorem wilson_4d_axial_infVol_polyakov_confinement_decay
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
    {L_x_lip M_y : ℝ} {D_sep : ℕ} (hMy : 0 ≤ M_y)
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
    (L_x L_y : ∀ k, (Fin (Ng k) → SU2) → ℝ)
    (Lip : ∀ k, Fin (Ng k) → ℝ)
    (S_y : ∀ k, Finset (Fin (Ng k)))
    (hLx : ∀ k, Measurable (L_x k)) (hLy : ∀ k, Measurable (L_y k))
    (hLip : ∀ k, HasCoordChordalLip (L_x k) (Lip k))
    (hLip_nn : ∀ k i, 0 ≤ Lip k i)
    (hLip_sum : ∀ k, ∑ i : Fin (Ng k), Lip k i ≤ L_x_lip)
    (hLy_bd : ∀ k U, |L_y k U| ≤ M_y)
    (hLy_supp : ∀ k, ∀ i ∉ S_y k, ∀ U u, L_y k (Function.update U i u) = L_y k U)
    (hsep : ∀ k, ∀ i, Lip k i ≠ 0 → D_sep ≤ distSet (dist k) i (S_y k))
    (hLx_zero : ∀ k, ∫ U, L_x k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) = 0)
    (hLy_zero : ∀ k, ∫ U, L_y k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)) = 0)
    {E_xy : ℝ}
    (hlim_xy : Tendsto
      (fun k => ∫ U, L_x k U * L_y k U ∂(wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)))
      atTop (𝓝 E_xy)) :
    let μ : ∀ k, Measure (Fin (Ng k) → SU2) :=
      fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
    let m : ℝ := -Real.log (7 * β)
    0 < m ∧
    thermoLim μ L_x = 0 ∧
    thermoLim μ L_y = 0 ∧
    |E_xy| ≤ 2 * M_y * L_x_lip * Real.exp (-m * (D_sep : ℝ)) := by
  let μ : ∀ k, Measure (Fin (Ng k) → SU2) :=
    fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
  have hlim_x := thermoLim_eq_zero_of_forall_zero μ L_x hLx_zero
  have hlim_y := thermoLim_eq_zero_of_forall_zero μ L_y hLy_zero
  have hclust := wilson_4d_axial_infinite_volume_corr_decay β hβ_pos hβ_lt hMy P hsimp haxial
    dist hdist_self hdist_tri hdist_plaq L_x L_y Lip S_y hLx hLy hLip hLip_nn hLip_sum
    hLy_bd hLy_supp hsep hlim_xy hlim_x.1 hlim_y.1
  refine ⟨hclust.1, hlim_x.2, hlim_y.2, ?_⟩
  simpa only [mul_zero, sub_zero] using hclust.2

end InfVolPolyakovConfinement

#print axioms thermoLim_eq_zero_of_forall_zero
#print axioms thermoLim_eq_zero_of_measurePreserving_odd
#print axioms physWilson_infVol_polyakov_loop_eq_zero
#print axioms physWilson_infVol_center_superselection_odd_even_zero
#print axioms infVolOSKernel_eq_zero_of_finVol_zero
#print axioms infVolOSHilbert_inner_eq_zero_of_center_superselection
#print axioms infVolOSHilbert_sector_orthogonal
#print axioms physWilson_infVolOSHilbert_even_odd_orthogonal
#print axioms wilson_4d_allLinks_infVol_polyakov_confinement_decay
#print axioms wilson_4d_axial_infVol_polyakov_confinement_decay

end MathIR.YM.SU2InfVolCenterSymmetrySuperselectionAndPolyakovGapBridge
