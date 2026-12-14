/-
  MathIR/YM/BridgeOneCentreEvenInvariance.lean
  --------------------------------------------
  BRIDGE-1: the canonical normalized Wilson transfer operator preserves the centre-even sector,
  and target ⟺ PTC on that sector on the canonical operator.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Main results.
  * `flipObs F f = f ∘ flipOn F` on bounded observables (any slice, any link set `F`).
  * `transferOp_commutes_flip`: for every plaquette-even `F`, `T (f ∘ flip) = (T f) ∘ flip`.
    The proof is the change of variables `V ↦ flipOn F V` under `sliceHaar`
    (`measurePreserving_flipOn`) together with kernel invariance (`wilsonTransferKernel_flipOn`).
  * `psi0_flip_invariant`: `ψ₀ ∘ flipOn F = ψ₀` for EVERY `PrincipalEigenpair` and every
    plaquette-even `F`.  It uses the existing Perron–Frobenius uniqueness
    `canonicalPrincipalEigenpair_unique` (SU2UnconditionalPerronFrobeniusAndOSGap); no extra
    hypothesis.
  * On `spatialTorus3D L`, with `IsCentreEvenObs f := CentreEven ⇑f` (the RS-4 predicate):
    - `transferOp_preserves_centreEven`, `transferOpNorm_preserves_centreEven`;
    - `ψ₀` is centre-even (`psi0_centreEven`);
    - `centreSector E` = gauge-invariant ∩ centre-even ∩ `ψ₀`-orthogonal (in `L²(sliceHaar)`)
      is `T_norm`-invariant (`transferOpNorm_maps_centreSector`).
  * `canonical_physicalTime_of_gap`: on `centreSector E`, a one-step contraction `(1 − c a)`
    gives `‖T_norm^{⌈τ/a⌉} f‖² ≤ e^{−2cτ} ‖f‖²` (instantiation of
    `physicalTime_of_fixedBox_gap`).
  * `canonical_target_iff_physicalTime`: both directions on the canonical operator and the
    canonical sector.  (PTC with `θ` ⇒ one-step `1 − ((1−θ)/(τ+a₀)) a`; one-step `1 − c a` ⇒
    PTC with `θ = e^{−cτ}`.)

  classification: derived_lemma; Category A infrastructure on the actual canonical objects.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - No transfer gap and no PTC at any coupling: both sides of the equivalence remain open.
  - The sector is a set of bounded observables with the `L²(sliceHaar)` quantities; passage to
    the operator norm on its `L²` closure (by density) is not formalized.
  - The Doob / `L²(π)` picture is not instantiated here (Haar picture only).
  - No statement about the three-slice law beyond `ψ₀` invariance (the conditional-expectation
    change of variables of RS-4 §3.1 is not formalized).
-/
import MathIR.YM.BridgeOneSoftModes
import MathIR.YM.BridgeOneFixedBoxTransfer
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.BridgeOneCentreEvenInvariance

open MeasureTheory
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneFixedBoxTransfer

noncomputable section

section General

variable {S : SpatialSlice} (F : S.Edge → Prop) [DecidablePred F]

/-- The flip action on bounded observables: `(flipObs F f) U = f (flipOn F U)`. -/
def flipObs (f : BoundedMeasurableObs (SpatialConfig S)) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := f (flipOn F U)
  measurable' := f.measurable'.comp (measurePreserving_flipOn F).measurable
  bounded' := by
    rcases f.bounded' with ⟨M, hM⟩
    exact ⟨M, fun U => hM (flipOn F U)⟩

@[simp] lemma flipObs_apply (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    flipObs F f U = f (flipOn F U) := rfl

/-- **`T` commutes with every plaquette-even sign flip.** -/
theorem transferOp_commutes_flip (hF : PlaqEven S F) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    transferOp S β (flipObs F f) = flipObs F (transferOp S β f) := by
  ext U
  have hmp := measurePreserving_flipOn F (S := S)
  change (∫ V, wilsonTransferKernel S β U V * f (flipOn F V) ∂(sliceHaar S)) =
    ∫ W, wilsonTransferKernel S β (flipOn F U) W * f W ∂(sliceHaar S)
  have hrew :
      (fun V => wilsonTransferKernel S β U V * f (flipOn F V)) =
        fun V => (fun W => wilsonTransferKernel S β (flipOn F U) W * f W) (flipOn F V) := by
    funext V
    dsimp only
    rw [wilsonTransferKernel_flipOn F hF β U V]
  rw [hrew]
  have hint : Integrable (fun W => wilsonTransferKernel S β (flipOn F U) W * f W) (sliceHaar S) :=
    kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) f (flipOn F U)
  have hmap := integral_map (μ := sliceHaar S)
    (f := fun W => wilsonTransferKernel S β (flipOn F U) W * f W)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

theorem transferOpNorm_commutes_flip (hF : PlaqEven S F) {β : ℝ} (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    transferOpNorm E (flipObs F f) = flipObs F (transferOpNorm E f) := by
  ext U
  change E.r0⁻¹ * transferOp S β (flipObs F f) U = E.r0⁻¹ * transferOp S β f (flipOn F U)
  rw [transferOp_commutes_flip F hF β f]
  rfl

/-- **The principal eigenvector is flip-invariant**, for every `PrincipalEigenpair` and every
plaquette-even `F` (Perron–Frobenius uniqueness, no extra hypothesis). -/
theorem psi0_flip_invariant (hF : PlaqEven S F) {β : ℝ} (E : PrincipalEigenpair S β)
    (U : SpatialConfig S) : E.ψ0 (flipOn F U) = E.ψ0 U := by
  let Eg : PrincipalEigenpair S β :=
    { r0 := E.r0
      r0_pos := E.r0_pos
      ψ0 := flipObs F E.ψ0
      m_ψ := E.m_ψ
      m_ψ_pos := E.m_ψ_pos
      ψ0_lower := fun U => E.ψ0_lower (flipOn F U)
      eigen := by
        rw [transferOp_commutes_flip F hF, E.eigen]
        ext U; rfl
      norm_sq_eq_one := by
        unfold l2NormSq
        have hmp := measurePreserving_flipOn F (S := S)
        have hint : Integrable (fun V => (E.ψ0 V) ^ 2) (sliceHaar S) :=
          (E.ψ0.pow 2).integrable (sliceHaar S)
        have hmap := integral_map (μ := sliceHaar S)
          (f := fun V => (E.ψ0 V) ^ 2)
          hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
        rw [hmp.map_eq] at hmap
        exact hmap.symm.trans E.norm_sq_eq_one }
  have h1 := (canonicalPrincipalEigenpair_unique S β Eg).2
  have h2 := (canonicalPrincipalEigenpair_unique S β E).2
  have := congrArg (fun f : BoundedMeasurableObs (SpatialConfig S) => f U) (h1.trans h2.symm)
  exact this

end General

section Torus

variable {L : ℕ} [NeZero L]

/-- Centre-even bounded observables (the RS-4 predicate `CentreEven` on the underlying
function). -/
def IsCentreEvenObs (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) : Prop :=
  CentreEven (⇑f)

theorem transferOp_preserves_centreEven (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (hf : IsCentreEvenObs f) :
    IsCentreEvenObs (transferOp (spatialTorus3D L) β f) := by
  intro i c U
  have hcomm := congrArg (fun h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) => h U)
    (transferOp_commutes_flip (centreSet i c) (centreSet_plaqEven i c) β f)
  have hEq : flipObs (centreSet i c) f = f := by
    ext V; exact hf i c V
  rw [hEq] at hcomm
  exact hcomm.symm

theorem transferOpNorm_preserves_centreEven {β : ℝ}
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) (hf : IsCentreEvenObs f) :
    IsCentreEvenObs (transferOpNorm E f) := by
  intro i c U
  change E.r0⁻¹ * transferOp (spatialTorus3D L) β f (flipOn (centreSet i c) U) =
    E.r0⁻¹ * transferOp (spatialTorus3D L) β f U
  rw [transferOp_preserves_centreEven β f hf i c U]

theorem psi0_centreEven {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β) :
    IsCentreEvenObs E.ψ0 := fun i c U =>
  psi0_flip_invariant (centreSet i c) (centreSet_plaqEven i c) E U

/-- The canonical sector: gauge-invariant, centre-even, `ψ₀`-orthogonal in `L²(sliceHaar)`. -/
def centreSector {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β) :
    Set (BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :=
  {f | IsGaugeInvariantObs (spatialTorus3D L) f ∧ IsCentreEvenObs f ∧
    l2Inner (sliceHaar (spatialTorus3D L)) E.ψ0 f = 0}

/-- **`T_norm` maps the canonical sector into itself.** -/
theorem transferOpNorm_maps_centreSector {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β) :
    ∀ f ∈ centreSector E, transferOpNorm E f ∈ centreSector E := by
  rintro f ⟨hg, hc, ho⟩
  refine ⟨?_, transferOpNorm_preserves_centreEven E f hc, ?_⟩
  · intro g U
    change E.r0⁻¹ * transferOp (spatialTorus3D L) β f (gaugeAct (spatialTorus3D L) g U) =
      E.r0⁻¹ * transferOp (spatialTorus3D L) β f U
    rw [transferOp_preserves_gaugeInvariant (spatialTorus3D L) β f hg g U]
  · rw [transferOpNorm_selfAdjoint, transferOpNorm_eigen]; exact ho

/-- **Canonical converse (one-step gap ⇒ PTC) on the canonical sector.** -/
theorem canonical_physicalTime_of_gap {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    {τ a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hca : c * a ≤ 1)
    (h1 : ∀ f ∈ centreSector E, l2NormSq (sliceHaar (spatialTorus3D L)) (transferOpNorm E f) ≤
      (1 - c * a) ^ 2 * l2NormSq (sliceHaar (spatialTorus3D L)) f) :
    ∀ f ∈ centreSector E,
      l2NormSq (sliceHaar (spatialTorus3D L)) ((transferOpNorm E)^[⌈τ / a⌉₊] f) ≤
        Real.exp (-(c * τ)) ^ 2 * l2NormSq (sliceHaar (spatialTorus3D L)) f := by
  have h := physicalTime_of_fixedBox_gap (sliceForm (spatialTorus3D L)) sliceForm_psd
    (transferOpNorm E) (centreSector E) (transferOpNorm_maps_centreSector E)
    (τ := τ) ha hc hca (by
      intro y hy
      simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h1 y hy)
  intro f hf
  simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h f hf

/-- **Target ⟺ PTC on the canonical operator and the canonical sector**, with explicit
constants: for mesh `a ∈ (0, a₀]`, physical time `τ > 0`, `N = ⌈τ/a⌉₊`,
(i) `‖T_normᴺ f‖² ≤ θ²‖f‖²` on the sector ⇒ `‖T_norm f‖² ≤ (1 − ((1−θ)/(τ+a₀)) a)²‖f‖²`;
(ii) `‖T_norm f‖² ≤ (1 − c a)²‖f‖²` on the sector ⇒ `‖T_normᴺ f‖² ≤ e^{−2cτ}‖f‖²`.
Two implications whose constants are not inverse (c → θ = e^{−cτ} → c' < c): an
equivalence only up to constants, not a logical iff at fixed `a`.  Non-triviality of the
sector (W ≠ {0}) is written, not formalized here. -/
theorem canonical_target_iff_physicalTime {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    {τ a a₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (∀ f ∈ centreSector E,
        l2NormSq (sliceHaar (spatialTorus3D L)) ((transferOpNorm E)^[⌈τ / a⌉₊] f) ≤
          θ ^ 2 * l2NormSq (sliceHaar (spatialTorus3D L)) f) →
      ∀ f ∈ centreSector E,
        l2NormSq (sliceHaar (spatialTorus3D L)) (transferOpNorm E f) ≤
          (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq (sliceHaar (spatialTorus3D L)) f) ∧
    (∀ c : ℝ, 0 ≤ c → c * a ≤ 1 →
      (∀ f ∈ centreSector E,
        l2NormSq (sliceHaar (spatialTorus3D L)) (transferOpNorm E f) ≤
          (1 - c * a) ^ 2 * l2NormSq (sliceHaar (spatialTorus3D L)) f) →
      ∀ f ∈ centreSector E,
        l2NormSq (sliceHaar (spatialTorus3D L)) ((transferOpNorm E)^[⌈τ / a⌉₊] f) ≤
          Real.exp (-(c * τ)) ^ 2 * l2NormSq (sliceHaar (spatialTorus3D L)) f) := by
  refine ⟨fun θ hθ0 hθ1 hPTC f hf => ?_, fun c hc hca h1 => canonical_physicalTime_of_gap E ha hc hca h1⟩
  have h := fixedBox_gap_of_physicalTime (sliceForm (spatialTorus3D L)) sliceForm_symm
    sliceForm_psd (transferOpNorm E) (transferOpNorm_symm_form E) f hτ ha haa hθ0 hθ1 (by
      simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using hPTC f hf)
  simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h

end Torus

end

/-! ## Axiom audit -/

#print axioms transferOp_commutes_flip
#print axioms transferOpNorm_commutes_flip
#print axioms psi0_flip_invariant
#print axioms transferOp_preserves_centreEven
#print axioms transferOpNorm_preserves_centreEven
#print axioms psi0_centreEven
#print axioms transferOpNorm_maps_centreSector
#print axioms canonical_physicalTime_of_gap
#print axioms canonical_target_iff_physicalTime

end MathIR.YM.BridgeOneCentreEvenInvariance
