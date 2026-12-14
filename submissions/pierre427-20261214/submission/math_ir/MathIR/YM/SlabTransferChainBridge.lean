/-
  MathIR/YM/SlabTransferChainBridge.lean
  --------------------------------------
  Exact identification of the temporal-gauge-reduced 4D SU(2) Wilson slab
  `slab4DTemporalFixed N hN T hT` (quaternion `SU2`, `canonicalHaarSU2`) with the open-boundary
  transfer-operator chain of `CanonicalTransferOperatorVacuum` on the 3D spatial torus
  `spatialTorus3D N` (`SU2Mat`, `su2Haar`) (`leanprover/lean4:v4.32.0`, Mathlib).

  Results.
  * `wilsonAction_slab_eq`: the slab Wilson action splits slice by slice,
      `S_slab(U) = β (Σ_t S₃(U_t) + Σ_{t<T} Σ_e ½ReTr(U_t(e) U_{t+1}(e)⁻¹))`,
    where `U_t` is the time-`t` spatial slice transported to `SU2Mat` by the trunk
    isomorphism `su2PhysicalEquivSU2Mat`.
  * `measurePreserving_pathOf`: product Haar measure on the reduced slab links is carried
    exactly to the transfer-chain path measure `pathHaar (spatialTorus3D N) (T + 1)`.
  * `wilsonBoltzmann_slab_eq`: slab weight `= w(U₀) · ∏_t K(U_t, U_{t+1}) · w(U_T)` with the
    boundary vector `w = exp((β/2) S₃)`.
  * `slab_integral_eq_openPathIntegral`: the slab integral of any product of slice observables
    is an open-boundary transfer-chain path integral.
  * `slab_twoPoint_eq_transfer`: for `T = a + b + r + 3`,
      `∫ f(U_{a+1}) g(U_{a+b+2}) e^{S_slab} dHaar = ⟨w, T^{a+1}(f · T^{b+1}(g · T^{r+1} w))⟩`.

  Purpose: the slab carries the proved volume-uniform decay
  `wilson_4d_slab_gauge_invariant_unconditional_covariance_exp_decay` (7|β| < 1), while the
  chain carries the transfer operator and its Perron–Frobenius vacuum.  This file is the
  first step towards reading that decay as decay of transfer-operator matrix elements; the
  remaining links (slice lift, covariance in matrix-element form, time distance, support
  facts) are in `SlabTransferDecay.lean`, and the infinite-time limit and contraction in
  `StrongCouplingTransferGap.lean`.

  Classification: Category A (bookkeeping between two existing encodings).

  what_it_does_not_establish:
  - No infinite-time limit and no spectral statement; the boundary vector `w` is not the
    vacuum, so finite-`T` matrix elements still carry boundary effects.
  - No statement about the full slab with temporal links; the temporal-gauge reduction of
    gauge-invariant integrals to the reduced slab is the existing
    `integral_gauge_invariant_slab4D_eq_spatial`.
  - The observables here are bounded measurable; the decay theorem needs continuous ones, so
    the gap argument downstream must use density of continuous gauge-invariant slice
    functions in the physical (gauge-invariant) L² sector, and the resulting gap is the gap
    of `T` on that sector.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2CanonicalHaarWeylUnificationBridge
import MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecayBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

open MeasureTheory

namespace MathIR.YM.SlabTransferChainBridge

open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2CanonicalHaarWeylUnification
open MathIR.YM.SU2WilsonTemporalGaugeUnconditionalDecay
open MathIR.YM.SU2Wilson4DLatticeGraphDistanceBridge

noncomputable section

variable {N : ℕ} [NeZero N] {T : ℕ}

/-- Time-`t` spatial slice of a reduced slab configuration, transported to `SU2Mat`. -/
def sliceCfg (hN : 3 ≤ N) (hT : 1 ≤ T) (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E)
    (t : Fin (T + 1)) : SpatialConfig (spatialTorus3D N) :=
  fun e => su2PhysicalEquivSU2Mat (U (spatialLinkEquiv N T (e.1, t, e.2)))

lemma stepCoord_eq_add_one (hN : 2 ≤ N) (c : Fin N) : stepCoord (by omega) c = c + 1 := by
  ext
  simp only [stepCoord, Fin.val_add]
  have h1 : (1 : Fin N).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [h1]

lemma shift3_eq (hN : 2 ≤ N) (x : Site3 N) (μ : Fin 3) :
    shift3 (by omega) x μ = (spatialTorus3D N).dst (x, μ) := by
  fin_cases μ <;> simp [shift3, spatialTorus3D, stepCoord_eq_add_one hN]

lemma halfReTr_phi4 (a b c d : SU2) :
    halfReTr (su2PhysicalEquivSU2Mat a * su2PhysicalEquivSU2Mat b *
      (su2PhysicalEquivSU2Mat c)⁻¹ * (su2PhysicalEquivSU2Mat d)⁻¹) = halfTr (a * b * c⁻¹ * d⁻¹) := by
  rw [← su2PhysicalEquivSU2Mat_inv, ← su2PhysicalEquivSU2Mat_inv,
    ← su2PhysicalEquivSU2Mat_mul, ← su2PhysicalEquivSU2Mat_mul, ← su2PhysicalEquivSU2Mat_mul,
    halfReTr_su2PhysicalEquivSU2Mat]

/-- Plane relabelling: slab planes `(0,1),(0,2),(1,2)` ↦ torus planes `0, 2, 1`. -/
def qmap : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

lemma qmap_bij : Function.Bijective qmap := by
  constructor
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all [qmap]
  · intro b; fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

@[simp] lemma qmap_qmap (q : Fin 3) : qmap (qmap q) = q := by
  fin_cases q <;> rfl

/-- Spatial slab plaquettes are spatial-torus plaquettes of the time slice. -/
theorem halfTr_slab_spatialPlaq (hN : 3 ≤ N) (hT : 1 ≤ T)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (x : Site3 N) (t : Fin (T + 1))
    (q : Fin 3) :
    halfTr (MathIR.YM.SU2PhysicalWilson.plaqHolonomy (slab4DTemporalFixed N hN T hT) U
        (slabPlaqEquiv N T (Sum.inl (x, t, q)))) =
      halfReTr (CanonicalTransferOperatorVacuum.plaqHolonomy (spatialTorus3D N) (sliceCfg hN hT U t)
        (x, qmap q)) := by
  have h2 : 2 ≤ N := by omega
  simp only [MathIR.YM.SU2PhysicalWilson.plaqHolonomy, orientedLink, slab4DTemporalFixed,
    Equiv.symm_apply_apply]
  fin_cases q
  · simp only [planeDirs3, qmap, CanonicalTransferOperatorVacuum.plaqHolonomy, spatialTorus3D,
      sliceCfg, if_true, Bool.false_eq_true, if_false, Fin.isValue, Fin.zero_eta]
    rw [shift3_eq h2, shift3_eq h2, halfReTr_phi4]
    simp [spatialTorus3D]
  · simp only [planeDirs3, qmap, CanonicalTransferOperatorVacuum.plaqHolonomy, spatialTorus3D,
      sliceCfg, if_true, Bool.false_eq_true, if_false, Fin.isValue, Fin.mk_one]
    rw [shift3_eq h2, shift3_eq h2, halfReTr_phi4, ← halfTr_inv]
    simp only [spatialTorus3D]
    congr 1
    group
    rfl
  · simp only [planeDirs3, qmap, CanonicalTransferOperatorVacuum.plaqHolonomy, spatialTorus3D,
      sliceCfg, if_true, Bool.false_eq_true, if_false, Fin.isValue]
    rw [shift3_eq h2, shift3_eq h2, halfReTr_phi4]
    simp [spatialTorus3D]

/-- Temporal slab plaquettes are the inter-slice kinetic terms. -/
theorem halfTr_slab_temporalPlaq (hN : 3 ≤ N) (hT : 1 ≤ T)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) (x : Site3 N) (t : Fin T)
    (μ : Fin 3) :
    halfTr (MathIR.YM.SU2PhysicalWilson.plaqHolonomy (slab4DTemporalFixed N hN T hT) U
        (slabPlaqEquiv N T (Sum.inr (x, t, μ)))) =
      halfReTr (sliceCfg hN hT U t.castSucc (x, μ) * (sliceCfg hN hT U t.succ (x, μ))⁻¹) := by
  simp only [MathIR.YM.SU2PhysicalWilson.plaqHolonomy, orientedLink, slab4DTemporalFixed,
    Equiv.symm_apply_apply, if_true, Bool.false_eq_true, if_false, sliceCfg]
  rw [← su2PhysicalEquivSU2Mat_inv, ← su2PhysicalEquivSU2Mat_mul, halfReTr_su2PhysicalEquivSU2Mat]
  congr 1
  group

/-- **Slice decomposition of the reduced slab Wilson action.** -/
theorem wilsonAction_slab_eq (hN : 3 ≤ N) (hT : 1 ≤ T) (β : ℝ)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) :
    wilsonAction β (slab4DTemporalFixed N hN T hT) U =
      β * (∑ t : Fin (T + 1), spatialWilsonAction (spatialTorus3D N) (sliceCfg hN hT U t) +
        ∑ t : Fin T, interSliceKinetic (spatialTorus3D N) (sliceCfg hN hT U t.castSucc)
          (sliceCfg hN hT U t.succ)) := by
  unfold wilsonAction
  congr 1
  have hre := Equiv.sum_comp
    (slabPlaqEquiv N T : _ ≃ Fin (slab4DTemporalFixed N hN T hT).P)
    (fun p => halfTr (MathIR.YM.SU2PhysicalWilson.plaqHolonomy
      (slab4DTemporalFixed N hN T hT) U p))
  refine hre.symm.trans ?_
  rw [Fintype.sum_sum_type]
  simp_rw [halfTr_slab_spatialPlaq hN hT, halfTr_slab_temporalPlaq hN hT]
  congr 1
  · -- spatial part
    unfold spatialWilsonAction
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun a => (a.2.1, (a.1, qmap a.2.2))
        invFun := fun b => (b.2.1, b.1, qmap b.2.2)
        left_inv := fun a => by simp [qmap_qmap]
        right_inv := fun b => by simp [qmap_qmap] } _ _ (fun a => rfl)
  · -- temporal part
    unfold interSliceKinetic
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun a => (a.2.1, (a.1, a.2.2))
        invFun := fun b => (b.2.1, b.1, b.2.2)
        left_inv := fun a => rfl
        right_inv := fun b => rfl } _ _ (fun a => rfl)

-- ============================================================================
-- Section 2: Haar transport from slab configurations to the transfer chain
-- ============================================================================

/-- The trunk isomorphism carries canonical Haar measure to `su2Haar`. -/
theorem measurePreserving_su2PhysicalEquivSU2Mat :
    MeasurePreserving su2PhysicalEquivSU2Mat canonicalHaarSU2 su2Haar := by
  refine ⟨su2PhysicalEquivSU2Mat.continuous.measurable, ?_⟩
  rw [canonicalHaarSU2_eq_map_su2MatHaar,
    Measure.map_map su2PhysicalEquivSU2Mat.continuous.measurable
      su2PhysicalEquivSU2Mat.symm.continuous.measurable]
  rw [su2PhysicalEquivSU2Mat.self_comp_symm, Measure.map_id]

/-- Product measures of probability measures commute with currying. -/
theorem measurePreserving_curry_pi {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X)
      (Measure.pi fun _ : ι × κ => μ) (Measure.pi fun _ : ι => Measure.pi fun _ : κ => μ) := by
  refine ⟨(MeasurableEquiv.curry ι κ X).measurable, ?_⟩
  have h := Measure.infinitePi_map_curry (ι := ι) (κ := κ) (X := X) (fun _ _ => μ)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

/-- Slab link index of `(t, (x, μ))`. -/
def slabIdx (N T : ℕ) : Fin (T + 1) × (Site3 N × Fin 3) ≃ Fin (3 * N ^ 3 * (T + 1)) :=
  { toFun := fun p => spatialLinkEquiv N T (p.2.1, p.1, p.2.2)
    invFun := fun i => (((spatialLinkEquiv N T).symm i).2.1,
      (((spatialLinkEquiv N T).symm i).1, ((spatialLinkEquiv N T).symm i).2.2))
    left_inv := fun p => by simp
    right_inv := fun i => by simp }

/-- The path of time slices of a reduced slab configuration. -/
def pathOf (hN : 3 ≤ N) (hT : 1 ≤ T) (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) :
    Fin (T + 1) → SpatialConfig (spatialTorus3D N) :=
  fun t => sliceCfg hN hT U t

/-- **Haar transport:** product Haar on the reduced slab links is carried by `pathOf` to the
    transfer-chain path measure `pathHaar (spatialTorus3D N) (T + 1)`. -/
theorem measurePreserving_pathOf (hN : 3 ≤ N) (hT : 1 ≤ T) :
    MeasurePreserving (pathOf hN hT)
      (prodHaarMeasure (slab4DTemporalFixed N hN T hT).E canonicalHaarSU2)
      (pathHaar (spatialTorus3D N) (T + 1)) := by
  -- A: reindex the links
  have hA := (measurePreserving_piCongrLeft (fun _ : Fin (3 * N ^ 3 * (T + 1)) =>
    canonicalHaarSU2) (slabIdx N T)).symm
  -- B: curry
  have hB := measurePreserving_curry_pi (ι := Fin (T + 1)) (κ := Site3 N × Fin 3)
    canonicalHaarSU2
  -- C: transport each coordinate
  have hC := measurePreserving_pi (fun _ : Fin (T + 1) =>
      Measure.pi fun _ : Site3 N × Fin 3 => canonicalHaarSU2)
    (fun _ : Fin (T + 1) => Measure.pi fun _ : Site3 N × Fin 3 => su2Haar)
    (fun _ => measurePreserving_pi (fun _ : Site3 N × Fin 3 => canonicalHaarSU2)
      (fun _ => su2Haar) (fun _ => measurePreserving_su2PhysicalEquivSU2Mat))
  have hcomp := hC.comp (hB.comp hA)
  have key : pathOf hN hT = (fun (a : Fin (T + 1) → Site3 N × Fin 3 → SU2) (i : Fin (T + 1)) =>
      fun j => su2PhysicalEquivSU2Mat (a i j)) ∘
      ((MeasurableEquiv.curry (Fin (T + 1)) (Site3 N × Fin 3) SU2) ∘
        (MeasurableEquiv.piCongrLeft (fun _ => SU2) (slabIdx N T)).symm) := by
    funext U t e
    simp [pathOf, sliceCfg, slabIdx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
      MeasurableEquiv.curry, Function.curry]
  rw [key]
  exact hcomp

-- ============================================================================
-- Section 3: Weight factorization and the slab integral as an open transfer chain
-- ============================================================================

/-- Boundary factor `w(U) = exp((β/2) S₃(U))`. -/
def bdryWeight (β : ℝ) (U : SpatialConfig (spatialTorus3D N)) : ℝ :=
  Real.exp ((β / 2) * spatialWilsonAction (spatialTorus3D N) U)

/-- **Weight factorization:** slab Boltzmann weight = `w(U₀) · ∏ K(U_t, U_{t+1}) · w(U_T)`. -/
theorem wilsonBoltzmann_slab_eq (hN : 3 ≤ N) (hT : 1 ≤ T) (β : ℝ)
    (U : GaugeConfig (slab4DTemporalFixed N hN T hT).E) :
    wilsonBoltzmann β (slab4DTemporalFixed N hN T hT) U =
      bdryWeight β (pathOf hN hT U 0) *
        openPathWeight (spatialTorus3D N) β T (pathOf hN hT U) *
        bdryWeight β (pathOf hN hT U (Fin.last T)) := by
  set P := pathOf hN hT U
  have hP : ∀ t, sliceCfg hN hT U t = P t := fun t => rfl
  unfold wilsonBoltzmann bdryWeight openPathWeight wilsonTransferKernel
  rw [wilsonAction_slab_eq hN hT β U]
  simp only [hP]
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 := Fin.sum_univ_castSucc
    (fun t : Fin (T + 1) => spatialWilsonAction (spatialTorus3D N) (P t))
  have h2 := Fin.sum_univ_succ
    (fun t : Fin (T + 1) => spatialWilsonAction (spatialTorus3D N) (P t))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  linear_combination (β / 2) * h1 + (β / 2) * h2

/-- **The slab integral of slice observables is an open-boundary transfer-chain integral.**
    `F_t` is evaluated on the time-`t` slice; the boundary factors are multiplied into the
    first and last insertions. -/
theorem slab_integral_eq_openPathIntegral (hN : 3 ≤ N) (hT : 1 ≤ T) (β : ℝ)
    (F : Fin (T + 1) → OsterwalderSeiler.BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (w : OsterwalderSeiler.BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)))
    (hw : ∀ U, w U = bdryWeight β U) :
    ∫ U, (∏ t : Fin (T + 1), F t (pathOf hN hT U t)) *
        wilsonBoltzmann β (slab4DTemporalFixed N hN T hT) U
        ∂(prodHaarMeasure (slab4DTemporalFixed N hN T hT).E canonicalHaarSU2) =
      openPathIntegral (spatialTorus3D N) β T
        (fun t => (if t = 0 then w else 1) * F t * (if t = Fin.last T then w else 1)) := by
  have hmp := measurePreserving_pathOf (N := N) hN hT
  have h0T : (0 : Fin (T + 1)) ≠ Fin.last T := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hpt : ∀ U : GaugeConfig (slab4DTemporalFixed N hN T hT).E,
      (∏ t : Fin (T + 1), F t (pathOf hN hT U t)) *
          wilsonBoltzmann β (slab4DTemporalFixed N hN T hT) U =
        (fun P : Fin (T + 1) → SpatialConfig (spatialTorus3D N) =>
          (∏ t : Fin (T + 1), ((if t = 0 then w else 1) * F t *
            (if t = Fin.last T then w else 1)) (P t)) *
            openPathWeight (spatialTorus3D N) β T P) (pathOf hN hT U) := by
    intro U
    simp only [wilsonBoltzmann_slab_eq hN hT β U, OsterwalderSeiler.BoundedMeasurableObs.coe_mul,
      Finset.prod_mul_distrib]
    have hA : ∏ t : Fin (T + 1), (if t = 0 then w else 1) (pathOf hN hT U t) =
        bdryWeight β (pathOf hN hT U 0) := by
      rw [Finset.prod_eq_single (0 : Fin (T + 1))]
      · simp [hw]
      · intro b _ hb; simp [hb]
      · simp
    have hB : ∏ t : Fin (T + 1), (if t = Fin.last T then w else 1) (pathOf hN hT U t) =
        bdryWeight β (pathOf hN hT U (Fin.last T)) := by
      rw [Finset.prod_eq_single (Fin.last T)]
      · simp [hw]
      · intro b _ hb; simp [hb]
      · simp
    rw [hA, hB]
    ring
  simp_rw [hpt]
  unfold openPathIntegral
  set G := fun P : Fin (T + 1) → SpatialConfig (spatialTorus3D N) =>
    (∏ t : Fin (T + 1), ((if t = 0 then w else 1) * F t *
      (if t = Fin.last T then w else 1)) (P t)) * openPathWeight (spatialTorus3D N) β T P
  have hG : Measurable G :=
    (Finset.measurable_prod _ fun t _ =>
      (((if t = 0 then w else 1) * F t * (if t = Fin.last T then w else 1)).measurable).comp
        (measurable_pi_apply t)).mul (openPathWeight_measurable _ β T)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hG.aestronglyMeasurable)]

-- ============================================================================
-- Section 4: Operator form of the slab two-point function
-- ============================================================================

open OsterwalderSeiler PhysicalWilsonTransferOperator in
/-- `ℕ`-indexed propagation: `propN 0 A = A 0`, `propN (n+1) A = A 0 · T (propN n (A ∘ succ))`. -/
def propN (S : SpatialSlice) (β : ℝ) :
    ℕ → (ℕ → BoundedMeasurableObs (SpatialConfig S)) → BoundedMeasurableObs (SpatialConfig S)
  | 0, A => A 0
  | n + 1, A => A 0 * transferOp S β (propN S β n fun k => A (k + 1))

open OsterwalderSeiler in
/-- Extension of a finite insertion sequence by `1`. -/
def extendObs {S : SpatialSlice} (n : ℕ) (F : Fin (n + 1) → BoundedMeasurableObs (SpatialConfig S))
    (k : ℕ) : BoundedMeasurableObs (SpatialConfig S) :=
  if h : k < n + 1 then F ⟨k, h⟩ else 1

open OsterwalderSeiler in
theorem iterObsPropagate_eq_propN (S : SpatialSlice) (β : ℝ) :
    ∀ (n : ℕ) (F : Fin (n + 1) → BoundedMeasurableObs (SpatialConfig S)),
      iterObsPropagate S β n F = propN S β n (extendObs n F)
  | 0, F => by simp [iterObsPropagate, propN, extendObs]
  | n + 1, F => by
    simp only [iterObsPropagate, propN]
    rw [iterObsPropagate_eq_propN S β n]
    have h0 : extendObs (n + 1) F 0 = F 0 := by simp [extendObs]
    have hs : extendObs n (fun t => F t.succ) = fun k => extendObs (n + 1) F (k + 1) := by
      funext k
      unfold extendObs
      by_cases hk : k < n + 1
      · rw [dif_pos hk, dif_pos (by omega)]; rfl
      · rw [dif_neg hk, dif_neg (by omega)]
    rw [h0, hs]

open OsterwalderSeiler in
lemma one_mul_obs {Ω : Type*} [MeasurableSpace Ω] (f : BoundedMeasurableObs Ω) :
    (1 : BoundedMeasurableObs Ω) * f = f := by
  ext x; simp

open OsterwalderSeiler in
/-- A run of `a` unit insertions is `T^a`. -/
theorem propN_ones (S : SpatialSlice) (β : ℝ) :
    ∀ (a n : ℕ) (A : ℕ → BoundedMeasurableObs (SpatialConfig S)), (∀ k < a, A k = 1) →
      propN S β (a + n) A = ((transferOp S β) ^ a) (propN S β n fun k => A (k + a))
  | 0, n, A, _ => by simp
  | a + 1, n, A, h => by
    rw [show a + 1 + n = (a + n) + 1 by omega]
    simp only [propN]
    rw [propN_ones S β a n (fun k => A (k + 1)) (fun k hk => h (k + 1) (by omega)),
      h 0 (by omega), one_mul_obs, pow_succ']
    show _ = transferOp S β (((transferOp S β) ^ a) _)
    congr 2

open OsterwalderSeiler in
/-- Insertion sequence for the two-point function: `w` at `0`, `f` at `a+1`, `g` at
    `a+b+2`, `w` at `a+b+r+3`, and `1` elsewhere. -/
def twoPointSeq {S : SpatialSlice} (a b r : ℕ) (w f g : BoundedMeasurableObs (SpatialConfig S))
    (k : ℕ) : BoundedMeasurableObs (SpatialConfig S) :=
  (if k = 0 then w else 1) * (if k = a + 1 then f else 1) * (if k = a + b + 2 then g else 1) *
    (if k = a + b + r + 3 then w else 1)

section TwoPointSeq

open OsterwalderSeiler

variable {S : SpatialSlice} (a b r : ℕ) (w f g : BoundedMeasurableObs (SpatialConfig S))

lemma twoPointSeq_zero : twoPointSeq a b r w f g 0 = w := by
  ext x; simp only [twoPointSeq]; split_ifs <;> first | omega | contradiction | simp_all

lemma twoPointSeq_f : twoPointSeq a b r w f g (a + 1) = f := by
  ext x; simp only [twoPointSeq]; split_ifs <;> first | omega | contradiction | simp_all

lemma twoPointSeq_g : twoPointSeq a b r w f g (a + b + 2) = g := by
  ext x; simp only [twoPointSeq]; split_ifs <;> first | omega | contradiction | simp_all

lemma twoPointSeq_last : twoPointSeq a b r w f g (a + b + r + 3) = w := by
  ext x; simp only [twoPointSeq]; split_ifs <;> first | omega | contradiction | simp_all

lemma twoPointSeq_one {k : ℕ} (h0 : k ≠ 0) (h1 : k ≠ a + 1) (h2 : k ≠ a + b + 2)
    (h3 : k ≠ a + b + r + 3) : twoPointSeq a b r w f g k = 1 := by
  ext x; simp only [twoPointSeq]; split_ifs <;> first | omega | contradiction | simp_all

end TwoPointSeq

open OsterwalderSeiler in
/-- **Operator form of the open-chain two-point function:**
    `propN (a+b+r+3) (twoPointSeq) = w · T^{a+1} (f · T^{b+1} (g · T^{r+1} w))`. -/
theorem propN_twoPointSeq (S : SpatialSlice) (β : ℝ) (a b r : ℕ)
    (w f g : BoundedMeasurableObs (SpatialConfig S)) :
    propN S β (a + b + r + 3) (twoPointSeq a b r w f g) =
      w * ((transferOp S β) ^ (a + 1)) (f * ((transferOp S β) ^ (b + 1))
        (g * ((transferOp S β) ^ (r + 1)) w)) := by
  -- step 1
  rw [show a + b + r + 3 = (a + (b + r + 2)) + 1 by omega]
  rw [propN.eq_2, twoPointSeq_zero]
  congr 1
  -- step 2: ones before `f`
  rw [propN_ones S β a (b + r + 2) (fun k => twoPointSeq a b r w f g (k + 1))
    (fun k hk => twoPointSeq_one a b r w f g (by omega) (by omega) (by omega) (by omega))]
  rw [pow_succ']
  show _ = transferOp S β (((transferOp S β) ^ a) _)
  congr 2
  -- step 3: insertion `f`
  rw [show b + r + 2 = (b + (r + 1)) + 1 by omega]
  rw [propN.eq_2, show 0 + a + 1 = a + 1 by omega, twoPointSeq_f]
  congr 1
  -- step 4: ones before `g`
  rw [propN_ones S β b (r + 1) (fun k => twoPointSeq a b r w f g (k + 1 + a + 1))
    (fun k hk => twoPointSeq_one a b r w f g (by omega) (by omega) (by omega) (by omega))]
  rw [pow_succ']
  show _ = transferOp S β (((transferOp S β) ^ b) _)
  congr 2
  -- step 5: insertion `g`
  rw [propN.eq_2, show 0 + b + 1 + a + 1 = a + b + 2 by omega, twoPointSeq_g]
  congr 1
  -- step 6: ones before the final `w`
  have h6 := propN_ones S β r 0 (fun k => twoPointSeq a b r w f g (k + 1 + b + 1 + a + 1))
    (fun k hk => twoPointSeq_one a b r w f g (by omega) (by omega) (by omega) (by omega))
  rw [Nat.add_zero] at h6
  rw [h6, pow_succ']
  show _ = transferOp S β (((transferOp S β) ^ r) _)
  congr 2
  rw [propN.eq_1, show 0 + r + 1 + b + 1 + a + 1 = a + b + r + 3 by omega, twoPointSeq_last]

open OsterwalderSeiler in
/-- Boundary factor as a bounded measurable observable. -/
def bdryObs (β : ℝ) : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)) where
  toFun := bdryWeight β
  measurable' := Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_spatialWilsonAction _))
  bounded' := ⟨Real.exp (|β / 2| * (Fintype.card (spatialTorus3D N).Plaq : ℝ)), fun U => by
    unfold bdryWeight
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_spatialWilsonAction_le _ U) (abs_nonneg _)⟩

open OsterwalderSeiler PhysicalWilsonTransferOperator in
/-- **Slab two-point function in transfer-operator form.**  For the reduced slab with
    `T = a + b + r + 3` time steps and slice observables `f` at time `a + 1` and `g` at time
    `a + b + 2`,
      `∫ f(U_{a+1}) g(U_{a+b+2}) e^{S_slab} dHaar =
         ⟨w, T^{a+1} (f · T^{b+1} (g · T^{r+1} w))⟩_{L²(sliceHaar)}`,
    with `w = exp((β/2) S₃)` the boundary vector. -/
theorem slab_twoPoint_eq_transfer (hN : 3 ≤ N) (a b r : ℕ) (β : ℝ)
    (f g : BoundedMeasurableObs (SpatialConfig (spatialTorus3D N))) :
    ∫ U, f (pathOf hN (by omega : 1 ≤ a + b + r + 3) U ⟨a + 1, by omega⟩) *
        g (pathOf hN (by omega : 1 ≤ a + b + r + 3) U ⟨a + b + 2, by omega⟩) *
        wilsonBoltzmann β (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)) U
        ∂(prodHaarMeasure (slab4DTemporalFixed N hN (a + b + r + 3) (by omega)).E
          canonicalHaarSU2) =
      l2Inner (sliceHaar (spatialTorus3D N)) (bdryObs β)
        (((transferOp (spatialTorus3D N) β) ^ (a + 1))
          (f * ((transferOp (spatialTorus3D N) β) ^ (b + 1))
            (g * ((transferOp (spatialTorus3D N) β) ^ (r + 1)) (bdryObs β)))) := by
  set T := a + b + r + 3 with hTdef
  have hT : 1 ≤ T := by omega
  set F : Fin (T + 1) → BoundedMeasurableObs (SpatialConfig (spatialTorus3D N)) :=
    fun t => (if t.val = a + 1 then f else 1) * (if t.val = a + b + 2 then g else 1)
  have hprod : ∀ U, (∏ t : Fin (T + 1), F t (pathOf hN hT U t)) =
      f (pathOf hN hT U ⟨a + 1, by omega⟩) * g (pathOf hN hT U ⟨a + b + 2, by omega⟩) := by
    intro U
    rw [Finset.prod_eq_mul (⟨a + 1, by omega⟩ : Fin (T + 1)) ⟨a + b + 2, by omega⟩]
    · simp only [F, BoundedMeasurableObs.coe_mul]
      rw [if_pos trivial, if_neg (show a + 1 ≠ a + b + 2 by omega),
        if_neg (show a + b + 2 ≠ a + 1 by omega), if_pos trivial]
      simp
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · intro c _ hc
      simp only [F, BoundedMeasurableObs.coe_mul]
      rw [if_neg (fun h => hc.1 (Fin.ext h)), if_neg (fun h => hc.2 (Fin.ext h))]
      simp
    · simp
    · simp
  have hint := slab_integral_eq_openPathIntegral (N := N) hN hT β F (bdryObs β) (fun _ => rfl)
  simp_rw [hprod] at hint
  rw [hint, openPathIntegral_eq_iter_transferOp, iterObsPropagate_eq_propN]
  have hext : extendObs T (fun t => (if t = 0 then bdryObs β else 1) * F t *
      (if t = Fin.last T then bdryObs β else 1)) = twoPointSeq a b r (bdryObs β) f g := by
    funext k
    unfold extendObs twoPointSeq
    by_cases hk : k < T + 1
    · rw [dif_pos hk]
      ext x
      simp only [F, BoundedMeasurableObs.coe_mul, Fin.ext_iff, Fin.val_zero, Fin.val_last]
      split_ifs <;> simp_all
    · rw [dif_neg hk]
      ext x
      simp only [BoundedMeasurableObs.coe_mul]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  rw [hext, propN_twoPointSeq]
  rfl

end

end MathIR.YM.SlabTransferChainBridge

#print axioms MathIR.YM.SlabTransferChainBridge.wilsonAction_slab_eq
#print axioms MathIR.YM.SlabTransferChainBridge.measurePreserving_pathOf
#print axioms MathIR.YM.SlabTransferChainBridge.wilsonBoltzmann_slab_eq
#print axioms MathIR.YM.SlabTransferChainBridge.slab_integral_eq_openPathIntegral
#print axioms MathIR.YM.SlabTransferChainBridge.slab_twoPoint_eq_transfer
