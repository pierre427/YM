/-
Copyright (c) 2026 Pierre Lamy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import MathIR.YM.SU2InfVolCenterSymmetrySuperselectionAndPolyakovGapBridge
import MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge

/-!
# Wave 20 Bridge (Wall 2): Unconditional Infinite-Volume Linear Static Quark–Antiquark Potential Confinement Floor on Continuous 4D `SU(2)` `wilsonMeasure`

Snaps Wave 19's unconditional infinite-volume Polyakov-loop confinement decay
(`SU2InfVolCenterSymmetrySuperselectionAndPolyakovGapBridge`) together with Wave 16's exact
strong-coupling mass-gap asymptotics (`SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge`)
to establish an **unconditional linear static quark–antiquark potential confinement lower bound**
directly on continuous 4D `SU(2)` `wilsonMeasure`:

### Main Results
1. **Exact Static Quark–Antiquark Potential Linear Lower Bound & Asymptotic String-Tension Floor (Section 1):**
   - `staticQuarkPotential E_xy := -Real.log |E_xy|` (unit thermal extent).
   - `linear_confinement_lower_bound_of_exp_decay`: whenever `0 < |E_xy| ≤ C * Real.exp (-m * D)`
     with `0 < C`, **`m * D - Real.log C ≤ staticQuarkPotential E_xy`**.
   - `asymptotic_string_tension_floor_of_exp_decay`: for ANY `ε > 0`, there exists `D₀ > 0`
     such that for all `D ≥ D₀`, **`(m - ε) * D ≤ staticQuarkPotential E_xy`** and
     **`m - ε ≤ staticQuarkPotential E_xy / D`** (strictly positive linear string-tension floor!).
   - `staticQuarkPotential_tendsto_atTop_of_exp_decay`: for `m > 0`, the static quark–antiquark
     potential diverges linearly to `+∞` as separation `D → ∞`.
2. **Unconditional Continuous 4D `SU(2)` `wilsonMeasure` Linear Confinement Masters (Section 2):**
   - `wilson_4d_allLinks_infVol_static_quark_linear_confinement_master` (`0 < β < 1 / 9`,
     slope `allLinksMassGap β = -Real.log (9 * β) > 0`): unbroken `ℤ₂` center symmetry
     (`E_∞(L_x) = E_∞(L_y) = 0`) AND
     **`allLinksMassGap β * D_sep - Real.log (2 * M_y * L_x_lip) ≤ staticQuarkPotential E_xy`**!
   - `wilson_4d_axial_infVol_static_quark_linear_confinement_master` (`0 < β < 1 / 7`,
     slope `axialMassGap β = -Real.log (7 * β) > 0`): exact axial-gauge counterpart!
   - `wilson_4d_static_quark_confinement_slope_diverge_strongCoupling`: both linear confinement
     slopes diverge to `+∞` as `β → 0⁺`, with `allLinksMassGap β < axialMassGap β`.

### `what_it_does_not_establish` (Honest Scope Boundary)
- The unconditional linear static quark–antiquark potential lower bounds on continuous 4D
  `SU(2)` `wilsonMeasure` are proved in the strong-coupling chordal-Dobrushin windows
  (`0 < β < 1 / 9` all-links, `0 < β < 1 / 7` axial gauge).
- Extending linear confinement and a positive string tension across the intermediate-coupling
  canyon `β ∈ [0.237, 904]` and taking the 4D continuum limit `a ↓ 0` (`β → ∞`) remain open.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace MathIR.YM.SU2InfVolStaticQuarkPotentialConfinementBridge

open MathIR.YM.SU2Unconditional4DWilsonInfiniteVolumeOSStateBridge
open MathIR.YM.SU2InfVolCenterSymmetrySuperselectionAndPolyakovGapBridge
open MathIR.YM.SU2InfVolOSSpectralGapAsymptoticsAndResolventBridge

-- ============================================================================
-- Section 1: Static Quark–Antiquark Potential Linear Lower Bound & String Tension
-- ============================================================================

section StaticQuarkPotential

/-- Static quark–antiquark potential `V(R) := -log |⟨L_x L_y⟩_∞|` (unit thermal extent). -/
noncomputable def staticQuarkPotential (E_xy : ℝ) : ℝ :=
  -Real.log |E_xy|

/-- For any correlator bounded by `1` in magnitude (`0 < |E_xy| ≤ 1`), the static potential
    is nonnegative. -/
theorem staticQuarkPotential_nonneg_of_abs_le_one {E_xy : ℝ}
    (hpos : 0 < |E_xy|) (hle : |E_xy| ≤ 1) :
    0 ≤ staticQuarkPotential E_xy := by
  unfold staticQuarkPotential
  have hlog : Real.log |E_xy| ≤ 0 := Real.log_nonpos hpos.le hle
  linarith

/-- **Exact Linear Confinement Lower Bound from Exponential Polyakov Decay:**
    Whenever `0 < |E_xy| ≤ C * exp(-m * D)` with `0 < C`, the static quark–antiquark potential
    satisfies **`m * D - log C ≤ V(E_xy)`**. -/
theorem linear_confinement_lower_bound_of_exp_decay {E_xy C m D : ℝ}
    (hpos : 0 < |E_xy|) (hC : 0 < C)
    (hdec : |E_xy| ≤ C * Real.exp (-m * D)) :
    m * D - Real.log C ≤ staticQuarkPotential E_xy := by
  have hlog := Real.log_le_log hpos hdec
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold staticQuarkPotential
  linarith

/-- **Asymptotic Linear String-Tension Floor (`V(D) / D ≥ m - ε`):**
    For any exponential decay rate `m`, prefactor `C > 0`, and tolerance `ε > 0`, there exists
    `D₀ > 0` such that for all separations `D ≥ D₀` and every correlator `E_xy` satisfying
    `0 < |E_xy| ≤ C * exp(-m * D)`,
    **`(m - ε) * D ≤ staticQuarkPotential E_xy`** and **`m - ε ≤ staticQuarkPotential E_xy / D`**. -/
theorem asymptotic_string_tension_floor_of_exp_decay {C m ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) :
    ∃ D₀ : ℝ, 0 < D₀ ∧ ∀ {E_xy D : ℝ},
      D₀ ≤ D → 0 < |E_xy| → |E_xy| ≤ C * Real.exp (-m * D) →
        (m - ε) * D ≤ staticQuarkPotential E_xy ∧
        m - ε ≤ staticQuarkPotential E_xy / D := by
  refine ⟨max 1 (Real.log C / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro E_xy D hD hpos hdec
  have hD_pos : 0 < D := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hD
  have hlogC_div : Real.log C / ε ≤ D := le_trans (le_max_right _ _) hD
  have hlogC_le : Real.log C ≤ ε * D := by
    have := (div_le_iff₀ hε).mp hlogC_div
    linarith
  have hlin := linear_confinement_lower_bound_of_exp_decay hpos hC hdec
  have hbound : (m - ε) * D ≤ staticQuarkPotential E_xy := by
    nlinarith
  refine ⟨hbound, (le_div_iff₀ hD_pos).mpr hbound⟩

/-- **Divergence of the Confining Static Quark–Antiquark Potential (`V(D) → +∞`):**
    If `0 < m` and `0 < C`, any sequence of Polyakov correlators satisfying
    `0 < |E D| ≤ C * exp(-m * D)` has `staticQuarkPotential (E D) → +∞` as `D → ∞`. -/
theorem staticQuarkPotential_tendsto_atTop_of_exp_decay {C m : ℝ}
    (hC : 0 < C) (hm : 0 < m)
    (E : ℕ → ℝ)
    (hpos : ∀ D : ℕ, 0 < |E D|)
    (hdec : ∀ D : ℕ, |E D| ≤ C * Real.exp (-m * (D : ℝ))) :
    Tendsto (fun D : ℕ => staticQuarkPotential (E D)) atTop atTop := by
  have hlin : Tendsto (fun D : ℕ => m * (D : ℝ) - Real.log C) atTop atTop := by
    have h1 : Tendsto (fun D : ℕ => m * (D : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hm tendsto_natCast_atTop_atTop
    exact h1.atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono
    (fun D => linear_confinement_lower_bound_of_exp_decay (hpos D) hC (hdec D)) hlin

end StaticQuarkPotential

-- ============================================================================
-- Section 2: Unconditional 4D `SU(2)` `wilsonMeasure` Linear Confinement Masters
-- ============================================================================

section FourDLinearConfinement

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.WilsonMultiLinkDobrushinUnconditionalGap
open MathIR.YM.WilsonDobrushinCovarianceAndUniqueness
open MathIR.YM.SU2InfiniteVolumeLimitAndExpDecay
open MathIR.YM.SU2WilsonGlauberHeatBathUniformGap
open MathIR.YM.SU2Unconditional4DHeatBathBubleyDyerSpectralGapBridge
open MathIR.YM.SU2Unconditional4DHeatBathChordalW1SpectralGapAndMixingBridge
open MathIR.YM.SU2Unconditional4DWilsonExponentialCorrelationDecayBridge

/-- **Master Theorem 1 — 4D All-Links (`0 < β < 1 / 9`) Unconditional Infinite-Volume Linear
    Static Quark–Antiquark Potential Confinement Floor:**
    Snaps Wave 19's Polyakov-loop confinement decay directly into the exact linear potential
    lower bound at slope **`allLinksMassGap β = -Real.log (9 * β) > 0`**:
    1. `0 < allLinksMassGap β`,
    2. `thermoLim μ L_x = 0 ∧ thermoLim μ L_y = 0` (unbroken `ℤ₂` center symmetry),
    3. **`allLinksMassGap β * D_sep - Real.log (2 * M_y * L_x_lip) ≤ staticQuarkPotential E_xy`**! -/
theorem wilson_4d_allLinks_infVol_static_quark_linear_confinement_master
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 9)
    {L_x_lip M_y : ℝ} {D_sep : ℕ} (hLx_lip_pos : 0 < L_x_lip) (hMy_pos : 0 < M_y)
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
      atTop (𝓝 E_xy))
    (hExy_pos : 0 < |E_xy|) :
    let μ : ∀ k, Measure (Fin (Ng k) → SU2) :=
      fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
    0 < allLinksMassGap β ∧
    thermoLim μ L_x = 0 ∧
    thermoLim μ L_y = 0 ∧
    allLinksMassGap β * (D_sep : ℝ) - Real.log (2 * M_y * L_x_lip) ≤
      staticQuarkPotential E_xy := by
  have hdec := wilson_4d_allLinks_infVol_polyakov_confinement_decay β hβ_pos hβ_lt hMy_pos.le
    P hsimp hdeg dist hdist_self hdist_tri hdist_plaq L_x L_y Lip S_y
    hLx hLy hLip hLip_nn hLip_sum hLy_bd hLy_supp hsep hLx_zero hLy_zero hlim_xy
  have hC : 0 < 2 * M_y * L_x_lip := by positivity
  refine ⟨hdec.1, hdec.2.1, hdec.2.2.1, ?_⟩
  exact linear_confinement_lower_bound_of_exp_decay hExy_pos hC hdec.2.2.2

/-- **Master Theorem 2 — 4D Axial Gauge (`0 < β < 1 / 7`) Unconditional Infinite-Volume Linear
    Static Quark–Antiquark Potential Confinement Floor:**
    Exact axial-gauge counterpart (`neighbor incidence ≤ 14`) at strictly larger slope
    **`axialMassGap β = -Real.log (7 * β) > 0`**! -/
theorem wilson_4d_axial_infVol_static_quark_linear_confinement_master
    (β : ℝ) (hβ_pos : 0 < β) (hβ_lt : β < 1 / 7)
    {L_x_lip M_y : ℝ} {D_sep : ℕ} (hLx_lip_pos : 0 < L_x_lip) (hMy_pos : 0 < M_y)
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
      atTop (𝓝 E_xy))
    (hExy_pos : 0 < |E_xy|) :
    let μ : ∀ k, Measure (Fin (Ng k) → SU2) :=
      fun k => wilsonMeasure (prodHaar (Fin (Ng k))) β (P k)
    0 < axialMassGap β ∧
    thermoLim μ L_x = 0 ∧
    thermoLim μ L_y = 0 ∧
    axialMassGap β * (D_sep : ℝ) - Real.log (2 * M_y * L_x_lip) ≤
      staticQuarkPotential E_xy := by
  have hdec := wilson_4d_axial_infVol_polyakov_confinement_decay β hβ_pos hβ_lt hMy_pos.le
    P hsimp haxial dist hdist_self hdist_tri hdist_plaq L_x L_y Lip S_y
    hLx hLy hLip hLip_nn hLip_sum hLy_bd hLy_supp hsep hLx_zero hLy_zero hlim_xy
  have hC : 0 < 2 * M_y * L_x_lip := by positivity
  refine ⟨hdec.1, hdec.2.1, hdec.2.2.1, ?_⟩
  exact linear_confinement_lower_bound_of_exp_decay hExy_pos hC hdec.2.2.2

/-- **Strong-Coupling Divergence (`β → 0⁺`) of Both 4D Linear Confinement Slopes:**
    Both `allLinksMassGap β = -log(9 β)` and `axialMassGap β = -log(7 β)` diverge to `+∞`
    as `β → 0⁺`, with `allLinksMassGap β < axialMassGap β` for every `β > 0`. -/
theorem wilson_4d_static_quark_confinement_slope_diverge_strongCoupling :
    Tendsto allLinksMassGap (𝓝[>] (0 : ℝ)) atTop ∧
    Tendsto axialMassGap (𝓝[>] (0 : ℝ)) atTop ∧
    (∀ β : ℝ, 0 < β → allLinksMassGap β < axialMassGap β) :=
  ⟨tendsto_allLinksMassGap_atTop, tendsto_axialMassGap_atTop,
    fun _ hβ => allLinksMassGap_lt_axialMassGap hβ⟩

end FourDLinearConfinement

#print axioms staticQuarkPotential_nonneg_of_abs_le_one
#print axioms linear_confinement_lower_bound_of_exp_decay
#print axioms asymptotic_string_tension_floor_of_exp_decay
#print axioms staticQuarkPotential_tendsto_atTop_of_exp_decay
#print axioms wilson_4d_allLinks_infVol_static_quark_linear_confinement_master
#print axioms wilson_4d_axial_infVol_static_quark_linear_confinement_master
#print axioms wilson_4d_static_quark_confinement_slope_diverge_strongCoupling

end MathIR.YM.SU2InfVolStaticQuarkPotentialConfinementBridge
