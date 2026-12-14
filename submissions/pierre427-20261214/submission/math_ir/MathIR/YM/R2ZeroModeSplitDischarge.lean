/-
  MathIR/YM/R2ZeroModeSplitDischarge.lean
  ---------------------------------------
  Discharges the explicit `hsplit` hypothesis of `R2Assembly.canonical_ptc_of_zeroModeFull_split`
  via Radon–Nikodym on the pushforward ground-state measure `ν = Measure.map Z (groundStateMeasure E)`.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Main results:
  * `exists_bounded_condExp_rep`: for any probability measure `π` on a measurable space `X`,
    any measurable map `Z : X → Ω`, and any `q : BoundedMeasurableObs X`, there exists an
    everywhere-bounded measurable `g : BoundedMeasurableObs Ω` (constructed by clamping the
    Radon–Nikodym derivative of the shifted/scaled pushforward density `σ ≤ ν`, agreeing with
    the Radon–Nikodym derivative `ν`-a.e.) satisfying the exact conditional-expectation identity
    `∫ x, φ (Z x) * g (Z x) ∂π = ∫ x, φ (Z x) * q x ∂π` for every `φ : BoundedMeasurableObs Ω`.
  * `zeroModeCoord_hsplit`: for ANY `E : PrincipalEigenpair (spatialTorus3D L) β`, ANY
    `Z : ZeroModeCoord L Ω`, and ANY `f ∈ centreSector E`, there exist `gObs : BoundedMeasurableObs Ω`
    and `h ∈ centreSector E` such that:
    - `f = softObs E Z gObs + h` (exact pointwise equality in `BoundedMeasurableObs`),
    - `∀ φ : BoundedMeasurableObs Ω, l2Inner (sliceHaar (spatialTorus3D L)) (softObs E Z φ) h = 0`.
  * `zeroModeFull_hsplit_discharged`: specialization to `Z = zeroModeCoordFull L n α`, discharging
    `∀ f ∈ centreSector E, ∃ g ∈ softSpace E n α, ∃ h ∈ hardSpace E n α, f = g + h`.
  * `canonical_ptc_of_zeroModeFull_split_discharged`: wires `zeroModeFull_hsplit_discharged` into
    `R2Assembly.canonical_ptc_of_zeroModeFull_split`, removing `hsplit` completely and leaving
    ONLY `ZeroModeH2` (H2-res) and the hard-mode contraction `hH1` (H1-res) as separate explicit
    hypotheses.

  classification: constructive_discharge; Category C gap closure on the canonical objects.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - Uniqueness of the soft representative `gObs : BoundedMeasurableObs Ω` is only `ν`-a.e.
    (where `ν = Measure.map Z (groundStateMeasure E)`), not pointwise everywhere; clamping the
    Radon–Nikodym derivative yields a bounded measurable representative everywhere that agrees
    with the Radon–Nikodym derivative `ν`-a.e., which is sufficient for the exact pointwise
    decomposition `f = softObs E Z gObs + h` and `L²(sliceHaar)` orthogonality.
  - Does NOT prove H2 (`ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀`) at any coupling.
  - Does NOT prove H1 (the `⌈τ / a⌉₊`-step contraction `hH1` on `hardSpace E n α`) at any
    coupling.
  - No uniformity in lattice spacing `a` or spatial size `L`, no continuum limit, no mass gap.
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathIR.YM.R2Assembly

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeSplitDischarge

open scoped ENNReal
open MeasureTheory Filter
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2ZeroModeH2
open MathIR.YM.R2Assembly

noncomputable section

-- ============================================================================
-- Section 1: Bounded Radon–Nikodym Conditional-Expectation Representative
-- ============================================================================

/-- **Radon–Nikodym pushforward conditional-expectation representative.**
For any probability measure `π` on `X`, measurable coordinate `Z : X → Ω`, and bounded measurable
`q : BoundedMeasurableObs X`, there exists an everywhere-bounded measurable
`g : BoundedMeasurableObs Ω` such that
`∫ x, φ (Z x) * g (Z x) ∂π = ∫ x, φ (Z x) * q x ∂π`
for every `φ : BoundedMeasurableObs Ω`. -/
theorem exists_bounded_condExp_rep {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]
    (π : Measure X) [IsProbabilityMeasure π] {Z : X → Ω} (hZ : Measurable Z)
    (q : BoundedMeasurableObs X) :
    ∃ g : BoundedMeasurableObs Ω, ∀ φ : BoundedMeasurableObs Ω,
      ∫ x, φ (Z x) * g (Z x) ∂π = ∫ x, φ (Z x) * q x ∂π := by
  rcases q.bounded' with ⟨M, hM⟩
  set M₀ : ℝ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hq_le_M₀ : ∀ x, |q x| ≤ M₀ := fun x => le_trans (hM x) (le_max_left M 0)
  set c : ℝ := 2 * M₀ + 1
  have hc_pos : 0 < c := by linarith
  have hc_ne : c ≠ 0 := hc_pos.ne'
  set qScaled : X → ℝ := fun x => (q x + M₀) / c
  have hqScaled_meas : Measurable qScaled :=
    (q.measurable'.add measurable_const).div_const c
  have hqScaled_nonneg : ∀ x, 0 ≤ qScaled x := fun x => by
    have h1 : -M₀ ≤ q x := (abs_le.mp (hq_le_M₀ x)).1
    exact div_nonneg (by linarith) hc_pos.le
  have hqScaled_le_one : ∀ x, qScaled x ≤ 1 := fun x => by
    have h2 : q x ≤ M₀ := (abs_le.mp (hq_le_M₀ x)).2
    rw [div_le_one hc_pos]
    linarith
  set ν : Measure Ω := Measure.map Z π
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hZ.aemeasurable
  set π' : Measure X := π.withDensity (fun x => ENNReal.ofReal (qScaled x))
  set σ : Measure Ω := Measure.map Z π'
  have hσ_le_ν : σ ≤ ν := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.map_apply hZ hs, Measure.map_apply hZ hs,
      withDensity_apply _ (hZ hs)]
    calc
      ∫⁻ x in Z ⁻¹' s, ENNReal.ofReal (qScaled x) ∂π
          ≤ ∫⁻ _ in Z ⁻¹' s, (1 : ℝ≥0∞) ∂π := by
            refine setLIntegral_mono' (hZ hs) fun x _ => ?_
            exact ENNReal.ofReal_le_one.mpr (hqScaled_le_one x)
      _ = π (Z ⁻¹' s) := by simp
  haveI : IsFiniteMeasure σ := by
    refine ⟨lt_of_le_of_lt (hσ_le_ν Set.univ) ?_⟩
    exact measure_lt_top ν Set.univ
  have hσ_ac : σ ≪ ν := Measure.absolutelyContinuous_of_le hσ_le_ν
  have hr_le_one : σ.rnDeriv ν ≤ᵐ[ν] (1 : Ω → ℝ≥0∞) :=
    Measure.rnDeriv_le_one_of_le hσ_le_ν
  let gObs : BoundedMeasurableObs Ω :=
    { toFun := fun y => c * min ((σ.rnDeriv ν y).toReal) 1 - M₀
      measurable' :=
        (measurable_const.mul
          (((Measure.measurable_rnDeriv σ ν).ennreal_toReal).min measurable_const)).sub
          measurable_const
      bounded' := ⟨M₀ + 1, fun y => by
        have hmin0 : 0 ≤ min ((σ.rnDeriv ν y).toReal) 1 :=
          le_min ENNReal.toReal_nonneg zero_le_one
        have hmin1 : min ((σ.rnDeriv ν y).toReal) 1 ≤ 1 := min_le_right _ _
        rw [abs_le]
        constructor <;> nlinarith⟩ }
  refine ⟨gObs, fun φ => ?_⟩
  have h_ae_eq : ∀ᵐ y ∂ν, (gObs y + M₀) / c = (σ.rnDeriv ν y).toReal := by
    filter_upwards [hr_le_one] with y hy
    have htoReal_le : (σ.rnDeriv ν y).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top hy
      simpa using this
    change (c * min ((σ.rnDeriv ν y).toReal) 1 - M₀ + M₀) / c = (σ.rnDeriv ν y).toReal
    rw [min_eq_left htoReal_le]
    field_simp [hc_ne]
    ring
  have h_scaled_eq :
      ∫ x, φ (Z x) * ((gObs (Z x) + M₀) / c) ∂π = ∫ x, φ (Z x) * qScaled x ∂π := by
    have hmeas_lhs : Measurable (fun y => φ y * ((gObs y + M₀) / c)) :=
      φ.measurable'.mul ((gObs.measurable'.add measurable_const).div_const c)
    have h1 :
        ∫ x, φ (Z x) * ((gObs (Z x) + M₀) / c) ∂π =
          ∫ y, φ y * ((gObs y + M₀) / c) ∂ν :=
      (integral_map hZ.aemeasurable hmeas_lhs.aestronglyMeasurable).symm
    have h2 :
        ∫ y, φ y * ((gObs y + M₀) / c) ∂ν =
          ∫ y, (σ.rnDeriv ν y).toReal * φ y ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae_eq] with y hy
      rw [hy, mul_comm]
    have h3 : ∫ y, (σ.rnDeriv ν y).toReal * φ y ∂ν = ∫ y, φ y ∂σ :=
      integral_toReal_rnDeriv_mul hσ_ac
    have h4 : ∫ y, φ y ∂σ = ∫ x, φ (Z x) ∂π' :=
      integral_map hZ.aemeasurable φ.measurable'.aestronglyMeasurable
    have h5 : ∫ x, φ (Z x) ∂π' = ∫ x, φ (Z x) * qScaled x ∂π := by
      have hdens_meas : Measurable (fun x => ENNReal.ofReal (qScaled x)) :=
        ENNReal.measurable_ofReal.comp hqScaled_meas
      have hdens_lt : ∀ᵐ x ∂π, ENNReal.ofReal (qScaled x) < ⊤ :=
        Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp [ENNReal.toReal_ofReal (hqScaled_nonneg x), mul_comm]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hφ_int : Integrable (fun x => φ (Z x)) π :=
    ({ toFun := fun x => φ (Z x)
       measurable' := φ.measurable'.comp hZ
       bounded' := by
         rcases φ.bounded' with ⟨K, hK⟩
         exact ⟨K, fun x => hK (Z x)⟩ } : BoundedMeasurableObs X).integrable π
  have hφg_int : Integrable (fun x => φ (Z x) * gObs (Z x)) π :=
    ({ toFun := fun x => φ (Z x) * gObs (Z x)
       measurable' := (φ.measurable'.comp hZ).mul (gObs.measurable'.comp hZ)
       bounded' := by
         rcases φ.bounded' with ⟨K₁, hK₁⟩
         rcases gObs.bounded' with ⟨K₂, hK₂⟩
         refine ⟨max K₁ 0 * max K₂ 0, fun x => ?_⟩
         rw [abs_mul]
         exact mul_le_mul (le_trans (hK₁ _) (le_max_left _ _))
           (le_trans (hK₂ _) (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _) } :
      BoundedMeasurableObs X).integrable π
  have hφq_int : Integrable (fun x => φ (Z x) * q x) π :=
    ({ toFun := fun x => φ (Z x) * q x
       measurable' := (φ.measurable'.comp hZ).mul q.measurable'
       bounded' := by
         rcases φ.bounded' with ⟨K₁, hK₁⟩
         refine ⟨max K₁ 0 * M₀, fun x => ?_⟩
         rw [abs_mul]
         exact mul_le_mul (le_trans (hK₁ _) (le_max_left _ _))
           (hq_le_M₀ x) (abs_nonneg _) (le_max_right _ _) } :
      BoundedMeasurableObs X).integrable π
  have hLHS :
      ∫ x, φ (Z x) * ((gObs (Z x) + M₀) / c) ∂π =
        c⁻¹ * ((∫ x, φ (Z x) * gObs (Z x) ∂π) + M₀ * ∫ x, φ (Z x) ∂π) := by
    have hrew :
        (fun x => φ (Z x) * ((gObs (Z x) + M₀) / c)) =
          fun x => c⁻¹ * (φ (Z x) * gObs (Z x) + M₀ * φ (Z x)) := by
      funext x; ring
    rw [hrew, integral_const_mul, integral_add hφg_int (hφ_int.const_mul M₀), integral_const_mul]
  have hRHS :
      ∫ x, φ (Z x) * qScaled x ∂π =
        c⁻¹ * ((∫ x, φ (Z x) * q x ∂π) + M₀ * ∫ x, φ (Z x) ∂π) := by
    have hrew :
        (fun x => φ (Z x) * qScaled x) =
          fun x => c⁻¹ * (φ (Z x) * q x + M₀ * φ (Z x)) := by
      funext x; dsimp only [qScaled]; ring
    rw [hrew, integral_const_mul, integral_add hφq_int (hφ_int.const_mul M₀), integral_const_mul]
  rw [hLHS, hRHS] at h_scaled_eq
  have hcancel := mul_left_cancel₀ (inv_ne_zero hc_ne) h_scaled_eq
  linarith

-- ============================================================================
-- Section 2: General `ZeroModeCoord` Orthogonal Split on `centreSector E`
-- ============================================================================

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "Cfg" => SpatialConfig (spatialTorus3D L)
local notation "μL" => sliceHaar (spatialTorus3D L)

/-- Pointwise identity `ψ₀ * (ψ₀⁻¹ * f) = f` in `BoundedMeasurableObs`. -/
lemma psi0_mul_invPsi0_mul (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs Cfg) :
    E.ψ0 * (invPsi0 E * f) = f := by
  ext U
  change E.ψ0 U * ((E.ψ0 U)⁻¹ * f U) = f U
  rw [← mul_assoc, mul_inv_cancel₀ (E.ψ0_pos U).ne', one_mul]

/-- **General orthogonal split on `centreSector E` for any `ZeroModeCoord L Ω`.**
Every `f ∈ centreSector E` decomposes pointwise as `f = softObs E Z gObs + h` with
`h ∈ centreSector E` and `h ⊥ softObs E Z φ` in `L²(sliceHaar)` for all `φ`. -/
theorem zeroModeCoord_hsplit {Ω : Type} [MeasurableSpace Ω]
    (E : PrincipalEigenpair (spatialTorus3D L) β) (Z : ZeroModeCoord L Ω)
    (f : BoundedMeasurableObs Cfg) (hf : f ∈ centreSector E) :
    ∃ gObs : BoundedMeasurableObs Ω, ∃ h ∈ centreSector E,
      f = softObs E Z gObs + h ∧
      ∀ φ : BoundedMeasurableObs Ω, l2Inner μL (softObs E Z φ) h = 0 := by
  set q : BoundedMeasurableObs Cfg := invPsi0 E * f
  have hψq : E.ψ0 * q = f := psi0_mul_invPsi0_mul E f
  obtain ⟨gObs, hgObs⟩ :=
    exists_bounded_condExp_rep (groundStateMeasure E) Z.measurable q
  have hinner_eq : ∀ φ : BoundedMeasurableObs Ω,
      l2Inner μL (E.ψ0 * compObs Z φ) (E.ψ0 * compObs Z gObs) =
        l2Inner μL (E.ψ0 * compObs Z φ) f := fun φ => by
    rw [doobUnitary_inner E (compObs Z φ) (compObs Z gObs), ← hψq,
      doobUnitary_inner E (compObs Z φ) q]
    exact hgObs φ
  have hψ0_orth : l2Inner μL E.ψ0 (E.ψ0 * compObs Z gObs) = 0 := by
    let oneObs : BoundedMeasurableObs Ω :=
      { toFun := fun _ => 1
        measurable' := measurable_const
        bounded' := ⟨1, fun _ => by simp⟩ }
    have h1 : E.ψ0 * compObs Z oneObs = E.ψ0 := by
      ext U
      change E.ψ0 U * 1 = E.ψ0 U
      ring
    have h := hinner_eq oneObs
    rw [h1] at h
    exact h.trans hf.2.2
  have hsoft_eq : softObs E Z gObs = E.ψ0 * compObs Z gObs := by
    unfold softObs
    rw [hψ0_orth, zero_smul, sub_zero]
  set g : BoundedMeasurableObs Cfg := softObs E Z gObs
  set h : BoundedMeasurableObs Cfg := f - g
  have hg_mem : g ∈ centreSector E := softObs_mem_centreSector E Z gObs
  have hh_mem : h ∈ centreSector E := by
    refine ⟨?_, ?_, ?_⟩
    · intro γ U
      change f (gaugeAct (spatialTorus3D L) γ U) - g (gaugeAct (spatialTorus3D L) γ U) =
        f U - g U
      rw [hf.1 γ U, hg_mem.1 γ U]
    · intro i c U
      change f (flipOn (centreSet i c) U) - g (flipOn (centreSet i c) U) = f U - g U
      rw [hf.2.1 i c U, hg_mem.2.1 i c U]
    · change l2Inner μL E.ψ0 (f - g) = 0
      rw [l2Inner_sub_right, hf.2.2, hg_mem.2.2, sub_zero]
  refine ⟨gObs, h, hh_mem, ?_, ?_⟩
  · ext U
    change f U = g U + (f U - g U)
    ring
  · intro φ
    unfold softObs
    rw [l2Inner_sub_left, l2Inner_smul_left, hh_mem.2.2, mul_zero, sub_zero]
    change l2Inner μL (E.ψ0 * compObs Z φ) (f - g) = 0
    rw [l2Inner_sub_right, hsoft_eq, hinner_eq φ, sub_self]

-- ============================================================================
-- Section 3: Discharge of `hsplit` in `R2Assembly`
-- ============================================================================

/-- **Discharge of `hsplit` for `zeroModeCoordFull L n α`.**
Every `f ∈ centreSector E` decomposes pointwise as `f = g + h` with `g ∈ softSpace E n α` and
`h ∈ hardSpace E n α`. -/
theorem zeroModeFull_hsplit_discharged (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) :
    ∀ f ∈ centreSector E,
      ∃ g ∈ softSpace E n α, ∃ h ∈ hardSpace E n α, f = g + h := by
  intro f hf
  obtain ⟨gObs, h, hh_mem, hsum, horth⟩ :=
    zeroModeCoord_hsplit E (zeroModeCoordFull L n α) f hf
  refine ⟨softObs E (zeroModeCoordFull L n α) gObs, ⟨gObs, rfl⟩, h, ⟨hh_mem, ?_⟩, hsum⟩
  rintro _ ⟨φ, rfl⟩
  exact horth φ

/-- **PTC and the target gap from `zeroModeFull`, with `hsplit` discharged.**
Wires `zeroModeFull_hsplit_discharged` into `R2Assembly.canonical_ptc_of_zeroModeFull_split`,
leaving ONLY `ZeroModeH2` (H2-res) and the hard-mode contraction `hH1` (H1-res) as explicit
separate hypotheses. -/
theorem canonical_ptc_of_zeroModeFull_split_discharged
    (E : PrincipalEigenpair (spatialTorus3D L) β) (n : ℕ) (α : ℝ)
    {τ a a₀ θ θ₀ θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hsum : θ₀ + θ₁ ≤ θ ^ 2)
    (hH2 : ZeroModeH2 E (zeroModeCoordFull L n α) τ a θ₀)
    (hH1 : ∀ h ∈ hardSpace E n α,
      l2NormSq μL ((transferOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ centreSector E,
      l2NormSq μL (transferOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f :=
  canonical_ptc_of_zeroModeFull_split E n α hτ ha haa hθ0 hθ1 hθ₀ hθ₁ hsum
    (zeroModeFull_hsplit_discharged E n α) hH2 hH1

end

/-! ## Axiom audit -/

#print axioms exists_bounded_condExp_rep
#print axioms psi0_mul_invPsi0_mul
#print axioms zeroModeCoord_hsplit
#print axioms zeroModeFull_hsplit_discharged
#print axioms canonical_ptc_of_zeroModeFull_split_discharged

end MathIR.YM.R2ZeroModeSplitDischarge
