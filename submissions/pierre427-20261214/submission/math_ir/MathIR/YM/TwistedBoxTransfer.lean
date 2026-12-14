/-
  MathIR/YM/TwistedBoxTransfer.lean
  ---------------------------------
  TWISTED-BOX lane, bridge round 2 (2026-12-02).  `leanprover/lean4:v4.32.0`, Mathlib.
  The 't Hooft-twisted temporal-gauge transfer operator and the round-2 assembly with an
  empty soft space.

  What is kernel-checked here:
  * Part 1: the canonical construction is generic in the single-slice weight `V`:
    `potentialKernel`, `potentialTransferOp`, self-adjointness, POSITIVITY
    `potentialTransferOp_inner_nonneg` (Osterwalder–Seiler; only the temporal coupling is
    used), gauge / flip commutation; `transferOp_eq_potential` (canonical = instance
    `V = (β/2) S_spatial`, by `rfl`).
  * Part 2: `signedSpatialAction` (sign flip on any plaquette set `tw`), gauge invariance,
    centre-flip invariance, `twistedTransferKernel` (symmetric, positive, gauge invariant,
    factorises through the periodic kernel), `twistedTransferOp` (self-adjoint, `≥ 0`,
    commutes with gauge and plaquette-even flips), `twistedTransferOp_untwisted`.
  * Part 3: `tHooftTwist` (the `(1,1,1)` twist), `twistedSpatialWilsonAction`, centre-even.
  * Part 4: `TwistedEigenpair` (hypothesis structure, as `PrincipalEigenpair`),
    `twistedOpNorm`, `twistedSector`, invariance, `twisted_target_iff_physicalTime`,
    `twisted_ptc_of_split` (port of `canonical_ptc_of_split`), `twistedPTC_iff_H1res`.

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Existence/uniqueness of the twisted principal eigenpair (Krein–Rutman input; the
    periodic analogue `canonicalPrincipalEigenpair` is not ported), `ψ₀` centre-evenness, the
    Doob/`L²` contraction of `twistedOpNorm`, or nontriviality of `twistedSector`.
  - H1 on the twisted sector at any coupling.  `twistedPTC_iff_H1res` with `Soft = {0}` is a
    formal reduction; the identical statement holds in the periodic box.
  - Twisted→vacuum matching (vortex free energy), ℓ-uniformity, continuum limit, mass gap.
-/
import MathIR.YM.ResamplingTransferComparator
import MathIR.YM.R2HardModeAssembly

set_option autoImplicit false

namespace MathIR.YM.TwistedBoxTransfer

open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.ResamplingTransferComparator
open MathIR.YM.BridgeOneSoftModes
open MathIR.YM.BridgeOneFixedBoxTransfer
open MathIR.YM.BridgeOneCentreEvenInvariance
open MathIR.YM.R2HardModeAssembly

noncomputable section

/-! ## Part 1: the canonical construction is generic in the single-slice potential -/

section Potential

variable (S : SpatialSlice)

/-- Temporal-gauge transfer kernel with an arbitrary bounded measurable single-slice weight
`V` in place of `(β/2) S_spatial`:
`K_V(U, U') = e^{V(U)} · e^{β K_kin(U, U')} · e^{V(U')}`. -/
def potentialKernel (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ)
    (U U' : SpatialConfig S) : ℝ :=
  Real.exp (V U) * Real.exp (β * interSliceKinetic S U U') * Real.exp (V U')

theorem potentialKernel_pos (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ)
    (U U' : SpatialConfig S) : 0 < potentialKernel S V β U U' := by
  unfold potentialKernel; positivity

theorem potentialKernel_symm (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ)
    (U U' : SpatialConfig S) : potentialKernel S V β U U' = potentialKernel S V β U' U := by
  unfold potentialKernel; rw [interSliceKinetic_symm]; ring

lemma measurable_potentialKernel (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ) :
    Measurable (Function.uncurry (potentialKernel S V β)) := by
  unfold Function.uncurry potentialKernel
  exact ((Real.continuous_exp.measurable.comp (V.measurable'.comp measurable_fst)).mul
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_interSliceKinetic S)))).mul
    (Real.continuous_exp.measurable.comp (V.measurable'.comp measurable_snd))

/-- `K_V` as a `BoundedMeasurableKernel`. -/
def potentialKernelBM (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ) :
    BoundedMeasurableKernel (SpatialConfig S) where
  toFun := potentialKernel S V β
  measurable' := measurable_potentialKernel S V β
  bounded' := by
    obtain ⟨M, hM⟩ := V.bounded'
    refine ⟨Real.exp M * Real.exp (|β| * (Fintype.card S.Edge : ℝ)) * Real.exp M,
      fun U U' => ?_⟩
    rw [abs_of_pos (potentialKernel_pos S V β U U')]
    unfold potentialKernel
    have h1 : Real.exp (V U) ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp (hM U)).2
    have h3 : Real.exp (V U') ≤ Real.exp M := Real.exp_le_exp.mpr (abs_le.mp (hM U')).2
    have h2 : Real.exp (β * interSliceKinetic S U U') ≤
        Real.exp (|β| * (Fintype.card S.Edge : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have := abs_interSliceKinetic_le S U U'
      calc β * interSliceKinetic S U U' ≤ |β * interSliceKinetic S U U'| := le_abs_self _
        _ = |β| * |interSliceKinetic S U U'| := abs_mul _ _
        _ ≤ |β| * (Fintype.card S.Edge : ℝ) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    gcongr

/-- The transfer operator with single-slice weight `V`. -/
def potentialTransferOp (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) :=
  kernelOp (sliceHaar S) (potentialKernelBM S V β)

@[simp] lemma potentialTransferOp_apply (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) (U : SpatialConfig S) :
    potentialTransferOp S V β f U = ∫ W, potentialKernel S V β U W * f W ∂(sliceHaar S) := rfl

theorem potentialTransferOp_selfAdjoint (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ)
    (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) f (potentialTransferOp S V β g) =
      l2Inner (sliceHaar S) (potentialTransferOp S V β f) g := by
  unfold potentialTransferOp
  rw [l2Inner_kernelOp_eq_osKernelPairing, l2Inner_comm, l2Inner_kernelOp_eq_osKernelPairing]
  exact osKernelPairing_symm (sliceHaar S) (potentialKernelBM S V β)
    (potentialKernel_symm S V β) f g

/-- `−V` as a bounded observable. -/
def negObs (V : BoundedMeasurableObs (SpatialConfig S)) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := -V U
  measurable' := V.measurable'.neg
  bounded' := by
    obtain ⟨M, hM⟩ := V.bounded'
    exact ⟨M, fun U => by rw [abs_neg]; exact hM U⟩

theorem potentialKernel_eq_boltzmann (V : BoundedMeasurableObs (SpatialConfig S)) (β : ℝ)
    (U W : SpatialConfig S) :
    potentialKernel S V β U W =
      boltzmannKernel (negObs S V) (fun _ => β)
        (fun i => linkCoordObs S ((coordEquiv S).symm i)) U W := by
  unfold potentialKernel boltzmannKernel
  rw [← Real.exp_add, ← Real.exp_add, interSliceKinetic_eq_coordSum, Finset.mul_sum]
  congr 1
  change V U + _ + V W = -(-V U) - -V W + _
  have : ∀ i : Fin (Fintype.card (S.Edge × Fin 4)),
      β * (linkCoordObs S ((coordEquiv S).symm i) U * linkCoordObs S ((coordEquiv S).symm i) W) =
        β * linkCoordObs S ((coordEquiv S).symm i) U * linkCoordObs S ((coordEquiv S).symm i) W :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => this i]
  ring

/-- **Positivity `T_V ≥ 0` for every bounded single-slice weight `V`** (`β ≥ 0`).  The
Osterwalder–Seiler argument uses only the temporal (inter-slice) coupling; the slice weight
enters as a diagonal dressing.  This is the same proof as
`ResamplingTransferComparator.transferOp_inner_nonneg`, with `V` arbitrary. -/
theorem potentialTransferOp_inner_nonneg (V : BoundedMeasurableObs (SpatialConfig S))
    {β : ℝ} (hβ : 0 ≤ β) (g : BoundedMeasurableObs (SpatialConfig S)) :
    0 ≤ l2Inner (sliceHaar S) g (potentialTransferOp S V β g) := by
  unfold potentialTransferOp
  rw [l2Inner_kernelOp_eq_osKernelPairing]
  have hRP := osterwalder_seiler_boltzmann_reflection_positive (sliceHaar S)
    (negObs S V) (fun _ => β) (fun _ => hβ)
    (fun i => linkCoordObs S ((coordEquiv S).symm i))
  have hK : (⇑(potentialKernelBM S V β) : SpatialConfig S → SpatialConfig S → ℝ) =
      boltzmannKernel (negObs S V) (fun _ => β)
        (fun i => linkCoordObs S ((coordEquiv S).symm i)) := by
    funext U W; exact potentialKernel_eq_boltzmann S V β U W
  rw [hK]
  exact hRP g

/-- `(β/2) S_spatial` as a bounded observable. -/
def halfSpatialObs (β : ℝ) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := (β / 2) * spatialWilsonAction S U
  measurable' := (measurable_spatialWilsonAction S).const_mul (β / 2)
  bounded' := ⟨|β / 2| * (Fintype.card S.Plaq : ℝ), fun U => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_spatialWilsonAction_le S U) (abs_nonneg _)⟩

/-- **The canonical transfer operator is the instance `V = (β/2) S_spatial`.** -/
theorem transferOp_eq_potential (β : ℝ) :
    transferOp S β = potentialTransferOp S (halfSpatialObs S β) β := rfl

/-- Gauge commutation for a gauge-invariant weight. -/
theorem potentialTransferOp_commutes_gauge (V : BoundedMeasurableObs (SpatialConfig S))
    (hV : ∀ g U, V (gaugeAct S g U) = V U) (β : ℝ)
    (g : GaugeGroup S) (f : BoundedMeasurableObs (SpatialConfig S)) :
    potentialTransferOp S V β (gaugeRepObs S g f) = gaugeRepObs S g (potentialTransferOp S V β f) := by
  ext U
  have hmp := measurePreserving_gaugeAct S g
  change (∫ W, potentialKernel S V β U W * f (gaugeAct S g W) ∂(sliceHaar S)) =
    ∫ W, potentialKernel S V β (gaugeAct S g U) W * f W ∂(sliceHaar S)
  have hrew : (fun W => potentialKernel S V β U W * f (gaugeAct S g W)) =
      fun W => (fun X => potentialKernel S V β (gaugeAct S g U) X * f X) (gaugeAct S g W) := by
    funext W
    simp only [potentialKernel, hV, interSliceKinetic_gauge_invariant]
  rw [hrew]
  have hint : Integrable (fun X => potentialKernel S V β (gaugeAct S g U) X * f X) (sliceHaar S) :=
    kernelOp_integrable_right (sliceHaar S) (potentialKernelBM S V β) f (gaugeAct S g U)
  have hmap := integral_map (μ := sliceHaar S)
    (f := fun X => potentialKernel S V β (gaugeAct S g U) X * f X)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Flip commutation for a flip-invariant weight (any link set `F`). -/
theorem potentialTransferOp_commutes_flip (F : S.Edge → Prop) [DecidablePred F]
    (V : BoundedMeasurableObs (SpatialConfig S)) (hV : ∀ U, V (flipOn F U) = V U) (β : ℝ)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    potentialTransferOp S V β (flipObs F f) = flipObs F (potentialTransferOp S V β f) := by
  ext U
  have hmp := measurePreserving_flipOn F (S := S)
  change (∫ W, potentialKernel S V β U W * f (flipOn F W) ∂(sliceHaar S)) =
    ∫ W, potentialKernel S V β (flipOn F U) W * f W ∂(sliceHaar S)
  have hrew : (fun W => potentialKernel S V β U W * f (flipOn F W)) =
      fun W => (fun X => potentialKernel S V β (flipOn F U) X * f X) (flipOn F W) := by
    funext W
    simp only [potentialKernel, hV, interSliceKinetic_flipOn]
  rw [hrew]
  have hint : Integrable (fun X => potentialKernel S V β (flipOn F U) X * f X) (sliceHaar S) :=
    kernelOp_integrable_right (sliceHaar S) (potentialKernelBM S V β) f (flipOn F U)
  have hmap := integral_map (μ := sliceHaar S)
    (f := fun X => potentialKernel S V β (flipOn F U) X * f X)
    hmp.measurable.aemeasurable (by simpa [hmp.map_eq] using hint.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

end Potential

/-! ## Part 2: the signed (twisted) spatial action on any slice -/

section Signed

variable (S : SpatialSlice) (tw : S.Plaq → Prop) [DecidablePred tw]

/-- Plaquette sign `σ_p = −1` on the twist set, `+1` elsewhere. -/
def twSign (p : S.Plaq) : ℝ := if tw p then -1 else 1

lemma abs_twSign (p : S.Plaq) : |twSign S tw p| = 1 := by
  unfold twSign; split_ifs <;> simp

/-- **Twisted spatial Wilson action** `S_tw(U) = ∑_p σ_p · ½ Re Tr U_p`. -/
def signedSpatialAction (U : SpatialConfig S) : ℝ :=
  ∑ p : S.Plaq, twSign S tw p * halfReTr (plaqHolonomy S U p)

lemma measurable_signedSpatialAction : Measurable (signedSpatialAction S tw) := by
  unfold signedSpatialAction
  exact Finset.measurable_sum Finset.univ fun p _ =>
    measurable_const.mul (measurable_halfReTr.comp (measurable_plaqHolonomy S p))

lemma continuous_signedSpatialAction : Continuous (signedSpatialAction S tw) := by
  unfold signedSpatialAction
  exact continuous_finsetSum Finset.univ fun p _ =>
    continuous_const.mul (continuous_halfReTr.comp (continuous_plaqHolonomy S p))

lemma abs_signedSpatialAction_le (U : SpatialConfig S) :
    |signedSpatialAction S tw U| ≤ (Fintype.card S.Plaq : ℝ) := by
  unfold signedSpatialAction
  calc |∑ p : S.Plaq, twSign S tw p * halfReTr (plaqHolonomy S U p)|
      ≤ ∑ p : S.Plaq, |twSign S tw p * halfReTr (plaqHolonomy S U p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : S.Plaq, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_twSign, one_mul]; exact abs_le.mpr (halfReTr_mem_Icc _)
    _ = (Fintype.card S.Plaq : ℝ) := by simp

/-- **Gauge invariance of the twisted action.** -/
theorem signedSpatialAction_gauge_invariant (g : GaugeGroup S) (U : SpatialConfig S) :
    signedSpatialAction S tw (gaugeAct S g U) = signedSpatialAction S tw U := by
  unfold signedSpatialAction
  exact Finset.sum_congr rfl fun p _ => by rw [halfReTr_plaqHolonomy_gauge_invariant]

/-- **Centre-flip invariance of the twisted action** (every plaquette-even link set). -/
theorem signedSpatialAction_flipOn (F : S.Edge → Prop) [DecidablePred F] (hF : PlaqEven S F)
    (U : SpatialConfig S) :
    signedSpatialAction S tw (flipOn F U) = signedSpatialAction S tw U := by
  unfold signedSpatialAction
  exact Finset.sum_congr rfl fun p _ => by rw [plaqHolonomy_flipOn F hF]

/-- With the empty twist the signed action is the periodic Wilson action. -/
theorem signedSpatialAction_untwisted (U : SpatialConfig S) :
    signedSpatialAction S (fun _ => False) U = spatialWilsonAction S U := by
  unfold signedSpatialAction spatialWilsonAction twSign
  simp

/-- `(β/2) S_tw` as a bounded observable. -/
def twistedHalfObs (β : ℝ) : BoundedMeasurableObs (SpatialConfig S) where
  toFun U := (β / 2) * signedSpatialAction S tw U
  measurable' := (measurable_signedSpatialAction S tw).const_mul (β / 2)
  bounded' := ⟨|β / 2| * (Fintype.card S.Plaq : ℝ), fun U => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_signedSpatialAction_le S tw U) (abs_nonneg _)⟩

/-- **The twisted temporal-gauge transfer kernel**
`K_tw(U, U') = e^{(β/2) S_tw(U)} e^{β K_kin(U, U')} e^{(β/2) S_tw(U')}`. -/
def twistedTransferKernel (β : ℝ) (U U' : SpatialConfig S) : ℝ :=
  Real.exp ((β / 2) * signedSpatialAction S tw U) * Real.exp (β * interSliceKinetic S U U') *
    Real.exp ((β / 2) * signedSpatialAction S tw U')

lemma twistedTransferKernel_eq_potential (β : ℝ) :
    twistedTransferKernel S tw β = potentialKernel S (twistedHalfObs S tw β) β := rfl

theorem twistedTransferKernel_symm (β : ℝ) (U U' : SpatialConfig S) :
    twistedTransferKernel S tw β U U' = twistedTransferKernel S tw β U' U :=
  potentialKernel_symm S (twistedHalfObs S tw β) β U U'

theorem twistedTransferKernel_pos (β : ℝ) (U U' : SpatialConfig S) :
    0 < twistedTransferKernel S tw β U U' :=
  potentialKernel_pos S (twistedHalfObs S tw β) β U U'

theorem twistedTransferKernel_gauge_invariant (β : ℝ) (g : GaugeGroup S) (U U' : SpatialConfig S) :
    twistedTransferKernel S tw β (gaugeAct S g U) (gaugeAct S g U') =
      twistedTransferKernel S tw β U U' := by
  unfold twistedTransferKernel
  rw [signedSpatialAction_gauge_invariant, signedSpatialAction_gauge_invariant,
    interSliceKinetic_gauge_invariant]

/-- **Factorisation through the periodic kernel**: `K_tw = w(U) K(U, U') w(U')`,
`w = exp((β/2)(S_tw − S))`, i.e. `T_tw = M_w T M_w` with a positive bounded multiplier. -/
theorem twistedTransferKernel_factor (β : ℝ) (U U' : SpatialConfig S) :
    twistedTransferKernel S tw β U U' =
      Real.exp ((β / 2) * (signedSpatialAction S tw U - spatialWilsonAction S U)) *
        wilsonTransferKernel S β U U' *
        Real.exp ((β / 2) * (signedSpatialAction S tw U' - spatialWilsonAction S U')) := by
  unfold twistedTransferKernel wilsonTransferKernel
  simp only [← Real.exp_add]
  congr 1; ring

/-- The twisted transfer operator. -/
def twistedTransferOp (β : ℝ) :
    BoundedMeasurableObs (SpatialConfig S) →ₗ[ℝ] BoundedMeasurableObs (SpatialConfig S) :=
  potentialTransferOp S (twistedHalfObs S tw β) β

theorem twistedTransferOp_selfAdjoint (β : ℝ) (f g : BoundedMeasurableObs (SpatialConfig S)) :
    l2Inner (sliceHaar S) f (twistedTransferOp S tw β g) =
      l2Inner (sliceHaar S) (twistedTransferOp S tw β f) g :=
  potentialTransferOp_selfAdjoint S _ β f g

/-- **Positivity of the twisted transfer operator**, `T_tw ≥ 0` for `β ≥ 0`. -/
theorem twistedTransferOp_inner_nonneg {β : ℝ} (hβ : 0 ≤ β)
    (g : BoundedMeasurableObs (SpatialConfig S)) :
    0 ≤ l2Inner (sliceHaar S) g (twistedTransferOp S tw β g) :=
  potentialTransferOp_inner_nonneg S _ hβ g

theorem twistedTransferOp_commutes_gauge (β : ℝ) (g : GaugeGroup S)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    twistedTransferOp S tw β (gaugeRepObs S g f) = gaugeRepObs S g (twistedTransferOp S tw β f) :=
  potentialTransferOp_commutes_gauge S _ (fun g U => by
    change (β / 2) * signedSpatialAction S tw (gaugeAct S g U) =
      (β / 2) * signedSpatialAction S tw U
    rw [signedSpatialAction_gauge_invariant]) β g f

theorem twistedTransferOp_commutes_flip (F : S.Edge → Prop) [DecidablePred F] (hF : PlaqEven S F)
    (β : ℝ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    twistedTransferOp S tw β (flipObs F f) = flipObs F (twistedTransferOp S tw β f) :=
  potentialTransferOp_commutes_flip S F _ (fun U => by
    change (β / 2) * signedSpatialAction S tw (flipOn F U) = (β / 2) * signedSpatialAction S tw U
    rw [signedSpatialAction_flipOn S tw F hF]) β f

/-- With the empty twist, the twisted transfer operator IS the canonical one. -/
theorem twistedTransferOp_untwisted (β : ℝ) :
    twistedTransferOp S (fun _ => False) β = transferOp S β := by
  rw [transferOp_eq_potential]
  unfold twistedTransferOp
  congr 1
  cases h : twistedHalfObs S (fun _ => False) β
  have : twistedHalfObs S (fun _ => False) β = halfSpatialObs S β := by
    unfold twistedHalfObs halfSpatialObs
    congr 1
    funext U; rw [signedSpatialAction_untwisted]
  rw [← h, this]

end Signed

/-! ## Part 3: the `(1,1,1)` 't Hooft twist on `spatialTorus3D L` -/

section Torus

variable {L : ℕ} [NeZero L]

/-- The standard `(1,1,1)` twist: in plane `(d, d+1)` the plaquettes with `x_d = x_{d+1} = 0`
(also used, by import, in `TwistedBoxFlat`). -/
def tHooftTwist (p : (spatialTorus3D L).Plaq) : Prop :=
  coord p.1 p.2 = 0 ∧ coord p.1 (p.2 + 1) = 0

instance : DecidablePred (tHooftTwist (L := L)) := fun p => by
  unfold tHooftTwist; infer_instance

/-- `twistedSpatialWilsonAction` on `spatialTorus3D L`. -/
def twistedSpatialWilsonAction (U : SpatialConfig (spatialTorus3D L)) : ℝ :=
  signedSpatialAction (spatialTorus3D L) tHooftTwist U

theorem twistedSpatialWilsonAction_gauge_invariant (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) :
    twistedSpatialWilsonAction (gaugeAct (spatialTorus3D L) g U) = twistedSpatialWilsonAction U :=
  signedSpatialAction_gauge_invariant _ _ g U

theorem twistedSpatialWilsonAction_centreEven :
    CentreEven (twistedSpatialWilsonAction (L := L)) := fun i c U =>
  signedSpatialAction_flipOn _ _ _ (centreSet_plaqEven i c) U

/-- The twisted transfer operator on the torus. -/
abbrev twistedTorusOp (β : ℝ) := twistedTransferOp (spatialTorus3D L) tHooftTwist β

/-! ## Part 4: twisted canonical sector and the round-2 assembly with empty soft space -/

/-- Principal eigenpair of the twisted operator (existence is an explicit spectral input,
exactly as for `PrincipalEigenpair`; not proved here). -/
structure TwistedEigenpair (L : ℕ) [NeZero L] (β : ℝ) where
  r0 : ℝ
  r0_pos : 0 < r0
  ψ0 : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))
  m_ψ : ℝ
  m_ψ_pos : 0 < m_ψ
  ψ0_lower : ∀ U, m_ψ ≤ ψ0 U
  eigen : twistedTorusOp β ψ0 = r0 • ψ0
  norm_sq_eq_one : l2NormSq (sliceHaar (spatialTorus3D L)) ψ0 = 1

variable {β : ℝ}

local notation "μL" => sliceHaar (spatialTorus3D L)

/-- `T_tw,norm = r₀⁻¹ T_tw`. -/
def twistedOpNorm (E : TwistedEigenpair L β) :
    BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) →ₗ[ℝ]
      BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) :=
  E.r0⁻¹ • twistedTorusOp β

theorem twistedOpNorm_eigen (E : TwistedEigenpair L β) : twistedOpNorm E E.ψ0 = E.ψ0 := by
  unfold twistedOpNorm
  change E.r0⁻¹ • twistedTorusOp β E.ψ0 = E.ψ0
  rw [E.eigen, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]

theorem twistedOpNorm_selfAdjoint (E : TwistedEigenpair L β)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    l2Inner μL f (twistedOpNorm E g) = l2Inner μL (twistedOpNorm E f) g := by
  unfold twistedOpNorm
  change l2Inner μL f (E.r0⁻¹ • twistedTorusOp β g) = l2Inner μL (E.r0⁻¹ • twistedTorusOp β f) g
  rw [l2Inner_smul_right, l2Inner_smul_left, twistedTransferOp_selfAdjoint]

theorem twistedOpNorm_inner_nonneg (hβ : 0 ≤ β) (E : TwistedEigenpair L β)
    (g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    0 ≤ l2Inner μL g (twistedOpNorm E g) := by
  unfold twistedOpNorm
  change 0 ≤ l2Inner μL g (E.r0⁻¹ • twistedTorusOp β g)
  rw [l2Inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr E.r0_pos.le) (twistedTransferOp_inner_nonneg _ _ hβ g)

/-- The twisted canonical sector: gauge-invariant, centre-even, `ψ₀`-orthogonal. -/
def twistedSector (E : TwistedEigenpair L β) :
    Set (BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :=
  {f | IsGaugeInvariantObs (spatialTorus3D L) f ∧ IsCentreEvenObs f ∧ l2Inner μL E.ψ0 f = 0}

theorem twistedOpNorm_maps_sector (E : TwistedEigenpair L β) :
    ∀ f ∈ twistedSector E, twistedOpNorm E f ∈ twistedSector E := by
  rintro f ⟨hg, hc, ho⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g U
    have hcomm := congrArg (fun h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) => h U)
      (twistedTransferOp_commutes_gauge (spatialTorus3D L) tHooftTwist β g f)
    have hEq : gaugeRepObs (spatialTorus3D L) g f = f := by ext V; exact hg g V
    rw [hEq] at hcomm
    have h' : twistedTorusOp β f (gaugeAct (spatialTorus3D L) g U) = twistedTorusOp β f U :=
      hcomm.symm
    change E.r0⁻¹ * twistedTorusOp β f (gaugeAct (spatialTorus3D L) g U) =
      E.r0⁻¹ * twistedTorusOp β f U
    rw [h']
  · intro i c U
    have hcomm := congrArg (fun h : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)) => h U)
      (twistedTransferOp_commutes_flip (spatialTorus3D L) tHooftTwist (centreSet i c)
        (centreSet_plaqEven i c) β f)
    have hEq : flipObs (centreSet i c) f = f := by ext V; exact hc i c V
    rw [hEq] at hcomm
    have h' : twistedTorusOp β f (flipOn (centreSet i c) U) = twistedTorusOp β f U :=
      hcomm.symm
    change E.r0⁻¹ * twistedTorusOp β f (flipOn (centreSet i c) U) =
      E.r0⁻¹ * twistedTorusOp β f U
    rw [h']
  · rw [twistedOpNorm_selfAdjoint, twistedOpNorm_eigen]; exact ho

lemma twistedOpNorm_symm_form (E : TwistedEigenpair L β)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    sliceForm (spatialTorus3D L) (twistedOpNorm E f) g =
      sliceForm (spatialTorus3D L) f (twistedOpNorm E g) := by
  simp only [sliceForm_apply]; exact (twistedOpNorm_selfAdjoint E f g).symm

lemma twisted_iterate_eq_pow (E : TwistedEigenpair L β) (N : ℕ) :
    ((twistedOpNorm E)^[N]) = ⇑(twistedOpNorm E ^ N) := (Module.End.coe_pow _ N).symm

/-- **Target ⟺ PTC on the twisted sector** (two implications, constants not inverse). -/
theorem twisted_target_iff_physicalTime (E : TwistedEigenpair L β)
    {τ a a₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      (∀ f ∈ twistedSector E,
        l2NormSq μL ((twistedOpNorm E)^[⌈τ / a⌉₊] f) ≤ θ ^ 2 * l2NormSq μL f) →
      ∀ f ∈ twistedSector E,
        l2NormSq μL (twistedOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f) ∧
    (∀ c : ℝ, 0 ≤ c → c * a ≤ 1 →
      (∀ f ∈ twistedSector E,
        l2NormSq μL (twistedOpNorm E f) ≤ (1 - c * a) ^ 2 * l2NormSq μL f) →
      ∀ f ∈ twistedSector E,
        l2NormSq μL ((twistedOpNorm E)^[⌈τ / a⌉₊] f) ≤ Real.exp (-(c * τ)) ^ 2 * l2NormSq μL f) := by
  refine ⟨fun θ hθ0 hθ1 hPTC f hf => ?_, fun c hc hca h1 => ?_⟩
  · have h := fixedBox_gap_of_physicalTime (sliceForm (spatialTorus3D L)) sliceForm_symm
      sliceForm_psd (twistedOpNorm E) (twistedOpNorm_symm_form E) f hτ ha haa hθ0 hθ1 (by
        simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using hPTC f hf)
    simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h
  · have h := physicalTime_of_fixedBox_gap (sliceForm (spatialTorus3D L)) sliceForm_psd
      (twistedOpNorm E) (twistedSector E) (twistedOpNorm_maps_sector E)
      (τ := τ) ha hc hca (by
        intro y hy
        simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h1 y hy)
    intro f hf
    simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq] using h f hf

/-- **Round-2 assembly on the twisted operator** (port of `canonical_ptc_of_split`). -/
theorem twisted_ptc_of_split (E : TwistedEigenpair L β)
    {τ a a₀ θ θ₀ θ₁ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hsum : θ₀ + θ₁ ≤ θ ^ 2)
    (Soft Hard : Set (BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))))
    (hsplit : ∀ f ∈ twistedSector E, ∃ g ∈ Soft, ∃ h ∈ Hard, f = g + h ∧ l2Inner μL g h = 0)
    (hH2 : ∀ g ∈ Soft, l2NormSq μL ((twistedOpNorm E)^[⌈τ / a⌉₊] g) ≤ θ₀ * l2NormSq μL g)
    (hH1 : ∀ h ∈ Hard, l2NormSq μL ((twistedOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) :
    ∀ f ∈ twistedSector E,
      l2NormSq μL (twistedOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f := by
  refine (twisted_target_iff_physicalTime E hτ ha haa).1 θ hθ0 hθ1 ?_
  intro f hf
  obtain ⟨g, hgS, h, hhH, rfl, horth⟩ := hsplit f hf
  have := coupling_free_assembly (sliceForm (spatialTorus3D L)) sliceForm_symm sliceForm_psd
    (twistedOpNorm E ^ ⌈τ / a⌉₊) g h hθ₀ hθ₁ (by simpa only [sliceForm_apply] using horth)
    (by simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, twisted_iterate_eq_pow]
      using hH2 g hgS)
    (by simpa only [sliceForm_apply, l2Inner_self_eq_l2NormSq, twisted_iterate_eq_pow]
      using hH1 h hhH)
  simp only [sliceForm_apply, l2Inner_self_eq_l2NormSq, ← twisted_iterate_eq_pow] at this
  exact le_trans this (mul_le_mul_of_nonneg_right hsum (l2NormSq_nonneg _ _))

/-- **`twistedPTC_iff_H1res`.**  On the twisted canonical sector, with the soft space taken
EMPTY (`Soft = {0}`, `Hard = W_tw`):
(i)  H1-res on `Hard = W_tw` with `θ₁ ≤ θ²`, `θ ∈ [0,1]`, gives the one-step target
     `‖T f‖² ≤ (1 − ((1−θ)/(τ+a₀)) a)²‖f‖²` (via the round-2 assembly with `θ₀ = 0`);
(ii) the one-step target `1 − c a` gives H1-res with `θ₁ = e^{−2cτ}`.
So PTC on `W_tw` ⟺ H1-res alone, up to constants.  This is a formal reduction only: with
`Soft = {0}` it is as tautological as the same statement in the periodic box; the content of
"no torons" is that `Soft = {0}` is the physically natural choice (see report). -/
theorem twistedPTC_iff_H1res (E : TwistedEigenpair L β)
    {τ a a₀ : ℝ} (hτ : 0 < τ) (ha : 0 < a) (haa : a ≤ a₀) :
    (∀ θ θ₁ : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ θ₁ → θ₁ ≤ θ ^ 2 →
      (∀ h ∈ twistedSector E,
        l2NormSq μL ((twistedOpNorm E)^[⌈τ / a⌉₊] h) ≤ θ₁ * l2NormSq μL h) →
      ∀ f ∈ twistedSector E,
        l2NormSq μL (twistedOpNorm E f) ≤ (1 - (1 - θ) / (τ + a₀) * a) ^ 2 * l2NormSq μL f) ∧
    (∀ c : ℝ, 0 ≤ c → c * a ≤ 1 →
      (∀ f ∈ twistedSector E,
        l2NormSq μL (twistedOpNorm E f) ≤ (1 - c * a) ^ 2 * l2NormSq μL f) →
      ∀ h ∈ twistedSector E,
        l2NormSq μL ((twistedOpNorm E)^[⌈τ / a⌉₊] h) ≤ Real.exp (-(c * τ)) ^ 2 * l2NormSq μL h) := by
  refine ⟨fun θ θ₁ hθ0 hθ1 hθ₁ hle hH1 => ?_, fun c hc hca h1 =>
    (twisted_target_iff_physicalTime E hτ ha haa).2 c hc hca h1⟩
  refine twisted_ptc_of_split E hτ ha haa hθ0 hθ1 le_rfl hθ₁ (by linarith)
    {0} (twistedSector E) (fun f hf => ⟨0, rfl, f, hf, by simp, ?_⟩) ?_ hH1
  · unfold l2Inner; simp
  · rintro g rfl; simp [l2NormSq]

end Torus

end

/-! ## Axiom audit -/

#print axioms potentialTransferOp_inner_nonneg
#print axioms transferOp_eq_potential
#print axioms signedSpatialAction_gauge_invariant
#print axioms signedSpatialAction_flipOn
#print axioms twistedTransferKernel_symm
#print axioms twistedTransferKernel_factor
#print axioms twistedTransferOp_selfAdjoint
#print axioms twistedTransferOp_inner_nonneg
#print axioms twistedTransferOp_commutes_gauge
#print axioms twistedTransferOp_commutes_flip
#print axioms twistedTransferOp_untwisted
#print axioms twistedSpatialWilsonAction_centreEven
#print axioms twistedOpNorm_inner_nonneg
#print axioms twistedOpNorm_maps_sector
#print axioms twisted_target_iff_physicalTime
#print axioms twisted_ptc_of_split
#print axioms twistedPTC_iff_H1res

end MathIR.YM.TwistedBoxTransfer
