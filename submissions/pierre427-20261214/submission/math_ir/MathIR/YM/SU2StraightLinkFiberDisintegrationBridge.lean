/-
  MathIR/YM/SU2StraightLinkFiberDisintegrationBridge.lean
  -------------------------------------------------------
  P0 Straight-Link Fiber Haar Coordinate Change & Vacuum Disintegration (2026-12-02, `seq 3935`):
  Turns the straight-link `Φ₁`-fiber reconstruction (`spatialBlockMap b₁ L'`) into a
  measure-preserving product-Haar coordinate change
    `fiberCoordEquiv b₁ L' : CoarseConfig L' × FreeConfig b₁ L' ≃ᵐ SpatialConfig (spatialTorus3D (b₁ * L'))`,
  disintegrates the stationary vacuum law `groundStateMeasure E = ψ₀² dμ_slice` into the
  coarse marginal `coarseMarginalLaw E` and the normalized conditional vacuum law
  `fiberCondLaw E W` on the free coordinates `FreeConfig b₁ L'`, identifies
  `(groundStateMeasure E)[f | comap Φ₁]` a.e. with `∫ f ∂(fiberCondLaw E (Φ₁ U))`, and states
  the exact first fibre Poincaré target under `fiberCondLaw E W` feeding
  `SU2FirstScaleIncrementCoercivity.firstScale_coercivity_of_fiber_poincare_and_dissip_cmp`
  (`leanprover/lean4:v4.32.0`, targeted Mathlib imports only, zero `sorry`, zero `admit`,
  zero `axiom`, zero `native_decide`, zero warnings, standard axioms
  `[propext, Classical.choice, Quot.sound]` only).

  What IS formally proved (all KERNEL-CHECKED):
  1. **Section 1 — Nonclosing-Link Prefix & Exact Measurable Bijection `fiberCoordEquiv`:**
     - `ClosingEdge b₁ L' := {e // e ∈ closingEdges b₁ L'}` and
       `FreeEdge b₁ L' := {e // e ∉ closingEdges b₁ L'}`, `FreeConfig b₁ L' := FreeEdge b₁ L' → SU2Mat`.
     - `freeSegProd` & `prefixProd`: constructs each coarse edge's `(b₁ - 1)`-link skeleton prefix
       using *only* nonclosing links `u_free : FreeConfig b₁ L'` (`measurable_prefixProd`).
     - `closingEdgeEquiv : (spatialTorus3D L').Edge ≃ ClosingEdge b₁ L'`.
     - `fiberShear`: triangular coordinatewise left-translation measurable equivalence
       `(W, u_free) ↦ (fun e_c => (prefixProd u_free e_c)⁻¹ * W e_c, u_free)`.
     - `fiberCoordEquiv : SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' ≃ᵐ SpatialConfig (spatialTorus3D (b₁ * L'))`
       with exact inverse identities `spatialBlockMap_fiberCoordEquiv`
       (`spatialBlockMap b₁ L' (fiberCoordEquiv (W, u_free)) = W`) and
       `fiberCoordEquiv_symm_fst` (`((fiberCoordEquiv b₁ L').symm U).1 = spatialBlockMap b₁ L' U`).
  2. **Section 2 — Measure-Preserving Product-Haar Coordinate Change:**
     - `measurePreserving_leftTranslate`: for fixed `u_free`, the closing-to-coarse map
       `W ↦ (fun e_c => (prefixProd u_free e_c)⁻¹ * W e_c)` preserves `sliceHaar (spatialTorus3D L')`
       by `Measure.pi_map_pi` and `measurePreserving_mul_left su2Haar`.
     - `measurePreserving_fiberShear`: by Fubini/Tonelli on `(sliceHaar L').prod (freeHaar b₁ L')`.
     - **`measurePreserving_fiberCoordEquiv`**: full product-Haar measure preservation
       `MeasurePreserving (fiberCoordEquiv b₁ L') ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L')) (sliceHaar (spatialTorus3D (b₁ * L')))`,
       yielding the exact Haar Fubini integral identity `integral_sliceHaar_eq_fiberCoord`.
  3. **Section 3 — Exact `ψ₀²`-Haar Disintegration & Normalized Conditional Vacuum Law:**
     - `coarseMarginalZ E W := ∫ u_free, (E.ψ0 (fiberCoordEquiv (W, u_free)))² ∂(freeHaar b₁ L')`
       with strict positivity `coarseMarginalZ_pos` (`≥ E.m_ψ² > 0`) and measurability.
     - `coarseMarginalLaw E` (`IsProbabilityMeasure`) and normalized conditional vacuum law
       `fiberCondLaw E W` on `FreeConfig b₁ L'` (`IsProbabilityMeasure` for every `W`).
     - **`groundStateMeasure_disintegration_eq`**:
       `∫ U, f U ∂(groundStateMeasure E) = ∫ W, (∫ u_free, f (fiberCoordEquiv (W, u_free)) ∂(fiberCondLaw E W)) ∂(coarseMarginalLaw E)`.
     - **`condExp_phi1_eq_fiberCondLaw_ae`**: exact a.e. identification
       `(groundStateMeasure E)[f | comap (spatialBlockMap b₁ L') inferInstance] =ᵐ[groundStateMeasure E] fun U => ∫ u_free, f (fiberCoordEquiv (spatialBlockMap b₁ L' U, u_free)) ∂(fiberCondLaw E (spatialBlockMap b₁ L' U))`.
     - **`firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar`**: for any measurable coarse set
       `G_c`,
       `∫ U in (spatialBlockMap b₁ L')⁻¹' G_c, (f U - π[f | Φ₁] U)² dπ = ∫ W in G_c, centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv (W, u_free))) ∂(coarseMarginalLaw E)`.
  4. **Section 4 — First Fibre Poincaré Target under `fiberCondLaw E W`:**
     - **`firstScale_coercivity_of_normalized_fiber_poincare`**: reduces the first-scale coercivity
       bound `∫_{Φ₁⁻¹ G_c} (f - π[f | Φ₁])² dπ ≤ (C_fib * C_loc_to_doob) * doobDissip E k f`
       directly to a fibre Poincaré inequality on the normalized stationary law `fiberCondLaw E W`
       plus the separate fibre-to-Doob dissipation comparison.

  classification: derived_lemma (measure-preserving product-Haar straight-link fiber coordinate
    change, exact `ψ₀²`-Haar disintegration onto the normalized conditional vacuum law
    `fiberCondLaw E W`, a.e. conditional-expectation identification, and first fibre Poincaré
    target on `groundStateMeasure E`).
  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - Does NOT prove the fibre Poincaré inequality on `fiberCondLaw E W` uniformly in `L` or `β`.
  - Keeps the separate two-neighbor pinned law and the fibre-to-physical-Doob dissipation
    comparison (`C_loc_to_doob`) explicitly open.
  - Does NOT prove the 4D Yang–Mills mass gap (`scope: "exploratory_research"`).
  - Makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2FirstScaleIncrementCoercivityBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2FirstScaleIncrementCoercivity

namespace MathIR.YM.SU2StraightLinkFiberDisintegration

noncomputable section

-- ============================================================================
-- Section 1: Nonclosing-Link Prefix & Exact Measurable Bijection `fiberCoordEquiv`
-- ============================================================================

section FiberCoordEquiv

variable (b₁ L' : ℕ) [NeZero b₁] [NeZero L']

/-- Subtype of closing fine edges (`e ∈ closingEdges b₁ L'`). -/
abbrev ClosingEdge : Type := {e : (spatialTorus3D (b₁ * L')).Edge // e ∈ closingEdges b₁ L'}

/-- Subtype of free fine edges (`e ∉ closingEdges b₁ L'`). -/
abbrev FreeEdge : Type := {e : (spatialTorus3D (b₁ * L')).Edge // e ∉ closingEdges b₁ L'}

/-- Configuration space of the free fiber links. -/
abbrev FreeConfig : Type := FreeEdge b₁ L' → SU2Mat

/-- Normalized product Haar measure on the free fiber links. -/
def freeHaar : Measure (FreeConfig b₁ L') :=
  Measure.pi (fun _ : FreeEdge b₁ L' => su2Haar)

instance isProbabilityMeasure_freeHaar : IsProbabilityMeasure (freeHaar b₁ L') := by
  unfold freeHaar
  infer_instance

/-- Every skeleton link at offset `j < b₁ - 1` is strictly a nonclosing link (`∉ closingEdges`). -/
lemma step_lt_not_mem_closingEdges (e_c : (spatialTorus3D L').Edge) {j : ℕ} (hj : j < b₁ - 1) :
    ((shiftSite (scaleSite b₁ L' e_c.1) e_c.2 j, e_c.2) : (spatialTorus3D (b₁ * L')).Edge) ∉
      closingEdges b₁ L' := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨e_c', _, heq⟩
  exact step_lt_ne_closingEdge b₁ L' e_c e_c' hj heq

/-- Ordered `SU(2)` product of the first `n ≤ b₁ - 1` links of coarse edge `e_c`, built
exclusively from the nonclosing free coordinates `u_free : FreeConfig b₁ L'`. -/
def freeSegProd (u_free : FreeConfig b₁ L') (e_c : (spatialTorus3D L').Edge) :
    (n : ℕ) → n ≤ b₁ - 1 → SU2Mat
  | 0, _ => 1
  | n + 1, hn =>
      freeSegProd u_free e_c n (Nat.le_of_succ_le hn) *
        u_free ⟨(shiftSite (scaleSite b₁ L' e_c.1) e_c.2 n, e_c.2),
          step_lt_not_mem_closingEdges b₁ L' e_c (Nat.lt_of_succ_le hn)⟩

/-- Full `(b₁ - 1)`-link skeleton prefix of coarse edge `e_c`, depending ONLY on `u_free`. -/
def prefixProd (u_free : FreeConfig b₁ L') (e_c : (spatialTorus3D L').Edge) : SU2Mat :=
  freeSegProd b₁ L' u_free e_c (b₁ - 1) le_rfl

lemma measurable_freeSegProd (e_c : (spatialTorus3D L').Edge) (n : ℕ) (hn : n ≤ b₁ - 1) :
    Measurable (fun u_free : FreeConfig b₁ L' => freeSegProd b₁ L' u_free e_c n hn) := by
  induction n with
  | zero =>
      simp only [freeSegProd]
      exact measurable_const
  | succ n ih =>
      simp only [freeSegProd]
      exact (ih (Nat.le_of_succ_le hn)).mul (measurable_pi_apply _)

lemma measurable_prefixProd (e_c : (spatialTorus3D L').Edge) :
    Measurable (fun u_free : FreeConfig b₁ L' => prefixProd b₁ L' u_free e_c) :=
  measurable_freeSegProd b₁ L' e_c (b₁ - 1) le_rfl

/-- Exact bijection between coarse edges `(spatialTorus3D L').Edge` and `ClosingEdge b₁ L'`. -/
def closingEdgeEquiv : (spatialTorus3D L').Edge ≃ ClosingEdge b₁ L' :=
  Equiv.ofBijective
    (fun e_c => ⟨closingEdge b₁ L' e_c, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => closingEdge_injective b₁ L' (congrArg Subtype.val h),
     fun ⟨e, he⟩ => by
       unfold closingEdges at he
       rcases Finset.mem_image.mp he with ⟨e_c, _, rfl⟩
       exact ⟨e_c, rfl⟩⟩

/-- Coordinatewise left-translation map on coarse configs conditional on `u_free`:
`W ↦ (fun e_c => (prefixProd u_free e_c)⁻¹ * W e_c)`. -/
def leftTranslate (u_free : FreeConfig b₁ L') :
    SpatialConfig (spatialTorus3D L') → SpatialConfig (spatialTorus3D L') :=
  fun W e_c => (prefixProd b₁ L' u_free e_c)⁻¹ * W e_c

/-- Triangular shear measurable equivalence `(W, u_free) ↦ (leftTranslate u_free W, u_free)`. -/
def fiberShear :
    SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' ≃ᵐ
      SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' where
  toFun p := (leftTranslate b₁ L' p.2 p.1, p.2)
  invFun q := (fun e_c => prefixProd b₁ L' q.2 e_c * q.1 e_c, q.2)
  left_inv p := by
    apply Prod.ext
    · funext e_c; simp [leftTranslate]
    · rfl
  right_inv q := by
    apply Prod.ext
    · funext e_c; simp [leftTranslate]
    · rfl
  measurable_toFun := by
    refine Measurable.prodMk ?_ measurable_snd
    refine measurable_pi_lambda _ fun e_c => ?_
    have h1 : Measurable (fun p : SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' =>
        (prefixProd b₁ L' p.2 e_c)⁻¹) :=
      ((measurable_prefixProd b₁ L' e_c).comp measurable_snd).inv
    have h2 : Measurable (fun p : SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' =>
        p.1 e_c) :=
      (measurable_pi_apply e_c).comp measurable_fst
    exact h1.mul h2
  measurable_invFun := by
    refine Measurable.prodMk ?_ measurable_snd
    refine measurable_pi_lambda _ fun e_c => ?_
    have h1 : Measurable (fun q : SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' =>
        prefixProd b₁ L' q.2 e_c) :=
      (measurable_prefixProd b₁ L' e_c).comp measurable_snd
    have h2 : Measurable (fun q : SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' =>
        q.1 e_c) :=
      (measurable_pi_apply e_c).comp measurable_fst
    exact h1.mul h2

/-- **Exact Straight-Link Fiber Coordinate Change (`CoarseConfig L' × FreeConfig b₁ L' ≃ᵐ Cfg (b₁ * L')`):**
Composed from `fiberShear`, `piCongrLeft closingEdgeEquiv`, and `(piEquivPiSubtypeProd).symm`. -/
def fiberCoordEquiv :
    SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' ≃ᵐ
      SpatialConfig (spatialTorus3D (b₁ * L')) :=
  (fiberShear b₁ L').trans
    (((MeasurableEquiv.piCongrLeft (fun _ : ClosingEdge b₁ L' => SU2Mat)
        (closingEdgeEquiv b₁ L')).prodCongr (MeasurableEquiv.refl (FreeConfig b₁ L'))).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : (spatialTorus3D (b₁ * L')).Edge => SU2Mat)
        (fun e => e ∈ closingEdges b₁ L')).symm)

lemma fiberCoordEquiv_apply_free (W : SpatialConfig (spatialTorus3D L'))
    (u_free : FreeConfig b₁ L') (e : (spatialTorus3D (b₁ * L')).Edge)
    (he : e ∉ closingEdges b₁ L') :
    fiberCoordEquiv b₁ L' (W, u_free) e = u_free ⟨e, he⟩ := by
  simp only [fiberCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.refl, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, Equiv.prodCongr_apply,
    dif_neg he, fiberShear]
  rfl

lemma fiberCoordEquiv_apply_closing (W : SpatialConfig (spatialTorus3D L'))
    (u_free : FreeConfig b₁ L') (e_c : (spatialTorus3D L').Edge) :
    fiberCoordEquiv b₁ L' (W, u_free) (closingEdge b₁ L' e_c) =
      (prefixProd b₁ L' u_free e_c)⁻¹ * W e_c := by
  have hmem : closingEdge b₁ L' e_c ∈ closingEdges b₁ L' :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsymm : (closingEdgeEquiv b₁ L').symm ⟨closingEdge b₁ L' e_c, hmem⟩ = e_c :=
    (closingEdgeEquiv b₁ L').symm_apply_apply e_c
  simp only [fiberCoordEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, Equiv.prodCongr_apply,
    dif_pos hmem, fiberShear]
  change (Equiv.piCongrLeft (fun _ : ClosingEdge b₁ L' => SU2Mat) (closingEdgeEquiv b₁ L'))
      (leftTranslate b₁ L' u_free W) ⟨closingEdge b₁ L' e_c, hmem⟩ = _
  rw [Equiv.piCongrLeft_apply]
  simp [hsymm, leftTranslate]

/-- **Exact Coarse Projection Identity:**
`spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)) = W` identically. -/
theorem spatialBlockMap_fiberCoordEquiv (W : SpatialConfig (spatialTorus3D L'))
    (u_free : FreeConfig b₁ L') :
    spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)) = W := by
  funext e_c
  unfold spatialBlockMap
  have hb : 1 ≤ b₁ := Nat.pos_of_ne_zero (NeZero.ne b₁)
  have hprefix : ∀ (n : ℕ) (hn : n ≤ b₁ - 1),
      segProd (fiberCoordEquiv b₁ L' (W, u_free)) (scaleSite b₁ L' e_c.1) e_c.2 n =
        freeSegProd b₁ L' u_free e_c n hn := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [segProd, freeSegProd]
        rw [ih (Nat.le_of_succ_le hn), fiberCoordEquiv_apply_free b₁ L' W u_free _
          (step_lt_not_mem_closingEdges b₁ L' e_c (Nat.lt_of_succ_le hn))]
  have hb_eq : b₁ = (b₁ - 1) + 1 := (Nat.sub_add_cancel hb).symm
  have hstep : segProd (fiberCoordEquiv b₁ L' (W, u_free)) (scaleSite b₁ L' e_c.1) e_c.2 b₁ =
      segProd (fiberCoordEquiv b₁ L' (W, u_free)) (scaleSite b₁ L' e_c.1) e_c.2 ((b₁ - 1) + 1) :=
    congrArg (segProd (fiberCoordEquiv b₁ L' (W, u_free)) (scaleSite b₁ L' e_c.1) e_c.2) hb_eq
  rw [hstep, segProd, hprefix (b₁ - 1) le_rfl]
  change prefixProd b₁ L' u_free e_c *
      fiberCoordEquiv b₁ L' (W, u_free) (closingEdge b₁ L' e_c) = W e_c
  rw [fiberCoordEquiv_apply_closing, ← mul_assoc, mul_inv_cancel, one_mul]

/-- The first coordinate of `(fiberCoordEquiv b₁ L').symm U` is literally `spatialBlockMap b₁ L' U`. -/
theorem fiberCoordEquiv_symm_fst (U : SpatialConfig (spatialTorus3D (b₁ * L'))) :
    ((fiberCoordEquiv b₁ L').symm U).1 = spatialBlockMap b₁ L' U := by
  have h := spatialBlockMap_fiberCoordEquiv b₁ L'
    ((fiberCoordEquiv b₁ L').symm U).1 ((fiberCoordEquiv b₁ L').symm U).2
  rw [Prod.mk.eta, MeasurableEquiv.apply_symm_apply] at h
  exact h.symm

end FiberCoordEquiv

-- ============================================================================
-- Section 2: Measure-Preserving Product-Haar Coordinate Change
-- ============================================================================

section HaarMeasurePreservation

variable (b₁ L' : ℕ) [NeZero b₁] [NeZero L']

/-- Conditional on any fixed free configuration `u_free`, the closing-to-coarse left translation
preserves `sliceHaar (spatialTorus3D L')`. -/
theorem measurePreserving_leftTranslate (u_free : FreeConfig b₁ L') :
    MeasurePreserving (leftTranslate b₁ L' u_free)
      (sliceHaar (spatialTorus3D L')) (sliceHaar (spatialTorus3D L')) := by
  refine ⟨?_, ?_⟩
  · refine measurable_pi_lambda _ fun e_c => ?_
    exact measurable_const.mul (measurable_pi_apply e_c)
  · unfold sliceHaar leftTranslate
    have hmap := Measure.pi_map_pi (μ := fun _ : (spatialTorus3D L').Edge => su2Haar)
      (f := fun e_c (u : SU2Mat) => (prefixProd b₁ L' u_free e_c)⁻¹ * u)
      (fun e_c => (measurePreserving_mul_left su2Haar
        ((prefixProd b₁ L' u_free e_c)⁻¹)).measurable.aemeasurable)
    refine hmap.trans ?_
    congr 1
    funext e_c
    exact (measurePreserving_mul_left su2Haar ((prefixProd b₁ L' u_free e_c)⁻¹)).map_eq

/-- By Fubini/Tonelli, the triangular shear `fiberShear` preserves the product Haar measure
`(sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L')`. -/
theorem measurePreserving_fiberShear :
    MeasurePreserving (fiberShear b₁ L')
      ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L'))
      ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L')) := by
  refine ⟨(fiberShear b₁ L').measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (fiberShear b₁ L').measurable hs]
  rw [Measure.prod_apply_symm ((fiberShear b₁ L').measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun u_free => ?_
  have hpre : (Prod.mk · u_free) ⁻¹' ((fiberShear b₁ L') ⁻¹' s) =
      (leftTranslate b₁ L' u_free) ⁻¹' ((Prod.mk · u_free) ⁻¹' s) := by
    ext W; rfl
  rw [hpre]
  have hslice_m : MeasurableSet ((Prod.mk · u_free) ⁻¹' s) :=
    hs.preimage (measurable_id.prodMk measurable_const)
  exact (measurePreserving_leftTranslate b₁ L' u_free).measure_preimage hslice_m.nullMeasurableSet

/-- **Main Haar Coordinate-Change Theorem:**
`fiberCoordEquiv b₁ L'` is an exact measure-preserving measurable equivalence from
`(sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L')` to `sliceHaar (spatialTorus3D (b₁ * L'))`. -/
theorem measurePreserving_fiberCoordEquiv :
    MeasurePreserving (fiberCoordEquiv b₁ L')
      ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L'))
      (sliceHaar (spatialTorus3D (b₁ * L'))) := by
  have hshear := measurePreserving_fiberShear b₁ L'
  have hcongr : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ClosingEdge b₁ L' => SU2Mat) (closingEdgeEquiv b₁ L'))
      (sliceHaar (spatialTorus3D L'))
      (Measure.pi (fun _ : ClosingEdge b₁ L' => su2Haar)) := by
    unfold sliceHaar
    exact measurePreserving_piCongrLeft (fun _ : ClosingEdge b₁ L' => su2Haar)
      (closingEdgeEquiv b₁ L')
  have hprod : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : ClosingEdge b₁ L' => SU2Mat)
          (closingEdgeEquiv b₁ L')).prodCongr (MeasurableEquiv.refl (FreeConfig b₁ L')))
      ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L'))
      ((Measure.pi (fun _ : ClosingEdge b₁ L' => su2Haar)).prod (freeHaar b₁ L')) :=
    hcongr.prod (MeasurePreserving.id (freeHaar b₁ L'))
  have hsplit : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : (spatialTorus3D (b₁ * L')).Edge => SU2Mat)
        (fun e => e ∈ closingEdges b₁ L'))
      (sliceHaar (spatialTorus3D (b₁ * L')))
      ((Measure.pi (fun _ : ClosingEdge b₁ L' => su2Haar)).prod (freeHaar b₁ L')) := by
    unfold sliceHaar freeHaar
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : (spatialTorus3D (b₁ * L')).Edge => su2Haar) (fun e => e ∈ closingEdges b₁ L')
  exact (hsplit.symm).comp (hprod.comp hshear)

/-- Exact product-Haar Fubini integral identity under `fiberCoordEquiv`. -/
theorem integral_sliceHaar_eq_fiberCoord
    {g : SpatialConfig (spatialTorus3D (b₁ * L')) → ℝ}
    (hg : Integrable g (sliceHaar (spatialTorus3D (b₁ * L')))) :
    ∫ U, g U ∂(sliceHaar (spatialTorus3D (b₁ * L'))) =
      ∫ W, (∫ u_free, g (fiberCoordEquiv b₁ L' (W, u_free)) ∂(freeHaar b₁ L'))
        ∂(sliceHaar (spatialTorus3D L')) := by
  have hmp := measurePreserving_fiberCoordEquiv b₁ L'
  have hcomp_int : Integrable (fun p : SpatialConfig (spatialTorus3D L') × FreeConfig b₁ L' =>
      g (fiberCoordEquiv b₁ L' p))
      ((sliceHaar (spatialTorus3D L')).prod (freeHaar b₁ L')) :=
    hmp.integrable_comp_emb (fiberCoordEquiv b₁ L').measurableEmbedding |>.mpr hg
  rw [← hmp.integral_comp (fiberCoordEquiv b₁ L').measurableEmbedding g, integral_prod _ hcomp_int]

end HaarMeasurePreservation

-- ============================================================================
-- Section 3: Exact `ψ₀²`-Haar Disintegration & Normalized Conditional Vacuum Law
-- ============================================================================

section VacuumDisintegration

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L'] {β : ℝ}

/-- Coarse marginal partition function `Z_coarse(W) = ∫ (E.ψ0 (fiberCoordEquiv (W, u_free)))² dμ_free`. -/
def coarseMarginalZ (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) : ℝ :=
  ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ∂(freeHaar b₁ L')

lemma coarseMarginalZ_ge_m_sq (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) :
    E.m_ψ ^ 2 ≤ coarseMarginalZ E W := by
  unfold coarseMarginalZ
  have hψ_bd : Integrable (fun u_free => (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2)
      (freeHaar b₁ L') := by
    obtain ⟨M, hM⟩ := E.ψ0.bounded'
    refine Integrable.of_bound
      (((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
        (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable)
      (M ^ 2) (Eventually.of_forall fun u_free => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : |E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))| ≤ M := hM _
    nlinarith [sq_abs (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))), abs_nonneg (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free)))]
  calc E.m_ψ ^ 2
      = ∫ _u, E.m_ψ ^ 2 ∂(freeHaar b₁ L') := by simp [probReal_univ]
    _ ≤ ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ∂(freeHaar b₁ L') := by
          refine integral_mono (integrable_const _) hψ_bd fun u_free => ?_
          have hlo := E.ψ0_lower (fiberCoordEquiv b₁ L' (W, u_free))
          nlinarith [E.m_ψ_pos]

lemma coarseMarginalZ_pos (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) :
    0 < coarseMarginalZ E W :=
  lt_of_lt_of_le (sq_pos_of_pos E.m_ψ_pos) (coarseMarginalZ_ge_m_sq E W)

lemma measurable_coarseMarginalZ (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) :
    Measurable (coarseMarginalZ E) := by
  unfold coarseMarginalZ
  exact ((E.ψ0.measurable'.comp (fiberCoordEquiv b₁ L').measurable).pow_const 2).stronglyMeasurable.integral_prod_right.measurable

/-- Coarse marginal probability measure `dμ_coarse(W) = coarseMarginalZ E W d(sliceHaar L')`. -/
def coarseMarginalLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) :
    Measure (SpatialConfig (spatialTorus3D L')) :=
  (sliceHaar (spatialTorus3D L')).withDensity (fun W => ENNReal.ofReal (coarseMarginalZ E W))

/-- **Normalized Conditional Vacuum Law on `FreeConfig b₁ L'`:**
`d(fiberCondLaw E W)(u_free) = ((E.ψ0 (fiberCoordEquiv (W, u_free)))² / coarseMarginalZ E W) d(freeHaar b₁ L')`. -/
def fiberCondLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) : Measure (FreeConfig b₁ L') :=
  (freeHaar b₁ L').withDensity
    (fun u_free => ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W))

lemma integrable_psi0_sq_fiber (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) :
    Integrable (fun u_free => (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2) (freeHaar b₁ L') := by
  obtain ⟨M, hM⟩ := E.ψ0.bounded'
  refine Integrable.of_bound
    (((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
      (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable)
    (M ^ 2) (Eventually.of_forall fun u_free => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : |E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))| ≤ M := hM _
  nlinarith [sq_abs (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))), abs_nonneg (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free)))]

instance isProbabilityMeasure_fiberCondLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L')) : IsProbabilityMeasure (fiberCondLaw E W) := by
  constructor
  unfold fiberCondLaw
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (fun u_free =>
      (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W) (freeHaar b₁ L') :=
    (integrable_psi0_sq_fiber E W).div_const _
  have hnn : ∀ u_free, 0 ≤ (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W :=
    fun _ => div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
  rw [integral_div, show ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 ∂(freeHaar b₁ L') =
      coarseMarginalZ E W from rfl, div_self (coarseMarginalZ_pos E W).ne', ENNReal.ofReal_one]

instance isProbabilityMeasure_coarseMarginalLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β) :
    IsProbabilityMeasure (coarseMarginalLaw E) := by
  constructor
  unfold coarseMarginalLaw
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hpsi_int : Integrable (fun U => (E.ψ0 U) ^ 2) (sliceHaar (spatialTorus3D (b₁ * L'))) :=
    (memLp_boundedObs (μ := sliceHaar (spatialTorus3D (b₁ * L'))) E.ψ0).integrable_sq
  have hZ_int : Integrable (coarseMarginalZ E) (sliceHaar (spatialTorus3D L')) := by
    have hcomp := (measurePreserving_fiberCoordEquiv b₁ L').integrable_comp_emb
      (fiberCoordEquiv b₁ L').measurableEmbedding |>.mpr hpsi_int
    exact hcomp.integral_prod_left
  have hZ_nn : ∀ W, 0 ≤ coarseMarginalZ E W := fun W => (coarseMarginalZ_pos E W).le
  rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (Eventually.of_forall hZ_nn)]
  have hsum : ∫ W, coarseMarginalZ E W ∂(sliceHaar (spatialTorus3D L')) = 1 := by
    unfold coarseMarginalZ
    rw [← integral_sliceHaar_eq_fiberCoord b₁ L' hpsi_int]
    exact E.norm_sq_eq_one
  rw [hsum, ENNReal.ofReal_one]

/-- Exact integral formula for `fiberCondLaw E W` against any bounded measurable observable. -/
theorem integral_fiberCondLaw (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (W : SpatialConfig (spatialTorus3D L'))
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    ∫ u_free, f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(fiberCondLaw E W) =
      (∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
          f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(freeHaar b₁ L')) /
        coarseMarginalZ E W := by
  unfold fiberCondLaw
  have hm_dens : Measurable (fun u_free =>
      ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W)) :=
    ((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
      (measurable_const.prodMk measurable_id))).pow_const 2 |>.div_const _).ennreal_ofReal
  have hlt : ∀ᵐ u_free ∂(freeHaar b₁ L'),
      ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm_dens hlt]
  have hpt : (fun u_free =>
      (ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 / coarseMarginalZ E W)).toReal •
        f (fiberCoordEquiv b₁ L' (W, u_free))) =
      fun u_free => ((E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
        f (fiberCoordEquiv b₁ L' (W, u_free))) / coarseMarginalZ E W := by
    ext u_free
    rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)]
    ring
  rw [hpt, integral_div]

/-- Fiber conditional mean `W ↦ ∫ u_free, f (fiberCoordEquiv (W, u_free)) ∂(fiberCondLaw E W)`. -/
def fiberCondMean (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))))
    (W : SpatialConfig (spatialTorus3D L')) : ℝ :=
  ∫ u_free, f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(fiberCondLaw E W)

lemma measurable_fiberCondMean (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    Measurable (fiberCondMean E f) := by
  have heq : fiberCondMean E f = fun W =>
      (∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
          f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(freeHaar b₁ L')) /
        coarseMarginalZ E W := by
    ext W; exact integral_fiberCondLaw E W f
  rw [heq]
  have hnum : Measurable (fun W =>
      ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
        f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(freeHaar b₁ L')) :=
    (((E.ψ0.measurable'.comp (fiberCoordEquiv b₁ L').measurable).pow_const 2).mul
      (f.measurable'.comp (fiberCoordEquiv b₁ L').measurable)).stronglyMeasurable.integral_prod_right.measurable
  exact hnum.div (measurable_coarseMarginalZ E)

/-- **Exact `ψ₀²`-Haar Disintegration Theorem (Set-Integral Form):**
For any measurable coarse set `G_c` and any `f : BoundedMeasurableObs`,
`∫ U in Φ₁⁻¹' G_c, f U ∂(groundStateMeasure E) = ∫ W in G_c, fiberCondMean E f W ∂(coarseMarginalLaw E)`. -/
theorem groundStateMeasure_setIntegral_disintegration
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    {G_c : Set (SpatialConfig (spatialTorus3D L'))} (hG_c : MeasurableSet G_c)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, f U ∂(groundStateMeasure E) =
      ∫ W in G_c, fiberCondMean E f W ∂(coarseMarginalLaw E) := by
  have hpre : MeasurableSet ((spatialBlockMap b₁ L') ⁻¹' G_c) :=
    hG_c.preimage (measurable_spatialBlockMap b₁ L')
  let f_ind : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) :=
    { toFun := ((spatialBlockMap b₁ L') ⁻¹' G_c).indicator (fun U => f U)
      measurable' := f.measurable'.indicator hpre
      bounded' := by
        obtain ⟨M, hM⟩ := f.bounded'
        refine ⟨max M 0, fun U => ?_⟩
        by_cases hU : U ∈ (spatialBlockMap b₁ L') ⁻¹' G_c
        · rw [Set.indicator_of_mem hU]
          exact le_max_of_le_left (hM U)
        · rw [Set.indicator_of_notMem hU, abs_zero]
          exact le_max_right M 0 }
  have hlhs : ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, f U ∂(groundStateMeasure E) =
      ∫ U, f_ind U ∂(groundStateMeasure E) :=
    (integral_indicator hpre).symm
  rw [hlhs, integral_groundStateMeasure E f_ind]
  have hint_prod : Integrable (fun U => (E.ψ0 U) ^ 2 * f_ind U)
      (sliceHaar (spatialTorus3D (b₁ * L'))) := by
    have hpt : (fun U => (E.ψ0 U) ^ 2 * f_ind U) = fun U => ((E.ψ0 * E.ψ0) * f_ind) U := by
      ext U; change (E.ψ0 U) ^ 2 * f_ind U = E.ψ0 U * E.ψ0 U * f_ind U; ring
    rw [hpt]
    exact ((E.ψ0 * E.ψ0) * f_ind).integrable (sliceHaar (spatialTorus3D (b₁ * L')))
  rw [integral_sliceHaar_eq_fiberCoord b₁ L' hint_prod]
  have hinner : ∀ W,
      (∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
          f_ind (fiberCoordEquiv b₁ L' (W, u_free)) ∂(freeHaar b₁ L')) =
        G_c.indicator (fun W => coarseMarginalZ E W * fiberCondMean E f W) W := by
    intro W
    by_cases hW : W ∈ G_c
    · have hmem : ∀ u_free, fiberCoordEquiv b₁ L' (W, u_free) ∈ (spatialBlockMap b₁ L') ⁻¹' G_c := by
        intro u_free
        change spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)) ∈ G_c
        rw [spatialBlockMap_fiberCoordEquiv]
        exact hW
      have hpt : (fun u_free => (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
          f_ind (fiberCoordEquiv b₁ L' (W, u_free))) =
          fun u_free => (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
            f (fiberCoordEquiv b₁ L' (W, u_free)) := by
        ext u_free
        change _ * Set.indicator _ _ _ = _
        rw [Set.indicator_of_mem (hmem u_free)]
      rw [hpt, Set.indicator_of_mem hW]
      have hmean := integral_fiberCondLaw E W f
      unfold fiberCondMean
      rw [hmean]
      field_simp [(coarseMarginalZ_pos E W).ne']
    · have hnot : ∀ u_free, fiberCoordEquiv b₁ L' (W, u_free) ∉ (spatialBlockMap b₁ L') ⁻¹' G_c := by
        intro u_free hmem
        change spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)) ∈ G_c at hmem
        rw [spatialBlockMap_fiberCoordEquiv] at hmem
        exact hW hmem
      have hpt : (fun u_free => (E.ψ0 (fiberCoordEquiv b₁ L' (W, u_free))) ^ 2 *
          f_ind (fiberCoordEquiv b₁ L' (W, u_free))) = fun _ => 0 := by
        ext u_free
        change _ * Set.indicator _ _ _ = 0
        rw [Set.indicator_of_notMem (hnot u_free), mul_zero]
      rw [hpt, integral_zero, Set.indicator_of_notMem hW]
  simp_rw [hinner]
  rw [integral_indicator hG_c]
  unfold coarseMarginalLaw
  have hmZ : Measurable (fun W => ENNReal.ofReal (coarseMarginalZ E W)) :=
    (measurable_coarseMarginalZ E).ennreal_ofReal
  have hlt : ∀ᵐ W ∂((sliceHaar (spatialTorus3D L')).restrict G_c),
      ENNReal.ofReal (coarseMarginalZ E W) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [restrict_withDensity hG_c, integral_withDensity_eq_integral_toReal_smul hmZ hlt]
  refine setIntegral_congr_fun hG_c fun W _ => ?_
  rw [smul_eq_mul, ENNReal.toReal_ofReal (coarseMarginalZ_pos E W).le]

/-- **Exact `ψ₀²`-Haar Disintegration Theorem (Full-Space Form):**
`∫ U, f U ∂(groundStateMeasure E) = ∫ W, (∫ u_free, f (fiberCoordEquiv (W, u_free)) ∂(fiberCondLaw E W)) ∂(coarseMarginalLaw E)`. -/
theorem groundStateMeasure_disintegration_eq
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    ∫ U, f U ∂(groundStateMeasure E) =
      ∫ W, (∫ u_free, f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(fiberCondLaw E W))
        ∂(coarseMarginalLaw E) := by
  have h := groundStateMeasure_setIntegral_disintegration E MeasurableSet.univ f
  simpa [fiberCondMean] using h

/-- **Exact `a.e.` Identification of `π[f | comap Φ₁]` with the Normalized Conditional Vacuum Law:**
`(groundStateMeasure E)[f | comap (spatialBlockMap b₁ L') inferInstance] =ᵐ[π] fun U => fiberCondMean E f (spatialBlockMap b₁ L' U)`. -/
theorem condExp_phi1_eq_fiberCondLaw_ae
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    (groundStateMeasure E)[fun U => f U |
        MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance] =ᵐ[groundStateMeasure E]
      fun U => fiberCondMean E f (spatialBlockMap b₁ L' U) := by
  let π := groundStateMeasure E
  have hm₁ : MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance ≤
      (inferInstance : MeasurableSpace (SpatialConfig (spatialTorus3D (b₁ * L')))) :=
    (measurable_spatialBlockMap b₁ L').comap_le
  haveI : SigmaFinite (π.trim hm₁) := (isFiniteMeasure_trim hm₁).toSigmaFinite
  have hmean_bd : ∀ W, |fiberCondMean E f W| ≤ (f.bounded'.choose) := by
    intro W
    have hM := f.bounded'.choose_spec
    unfold fiberCondMean
    calc |∫ u_free, f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(fiberCondLaw E W)|
        ≤ ∫ u_free, |f (fiberCoordEquiv b₁ L' (W, u_free))| ∂(fiberCondLaw E W) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _u_free, f.bounded'.choose ∂(fiberCondLaw E W) := by
            refine integral_mono ?_ (integrable_const _) fun u_free => hM _
            refine Integrable.of_bound
              ((continuous_abs.measurable.comp (f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
                (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
              f.bounded'.choose (Eventually.of_forall fun u_free => ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact hM _
      _ = f.bounded'.choose := by simp [probReal_univ]
  let g_obs : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) :=
    { toFun := fun U => fiberCondMean E f (spatialBlockMap b₁ L' U)
      measurable' := (measurable_fiberCondMean E f).comp (measurable_spatialBlockMap b₁ L')
      bounded' := ⟨f.bounded'.choose, fun U => hmean_bd (spatialBlockMap b₁ L' U)⟩ }
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance]
      (fun U => g_obs U) := by
    have hm : @Measurable (SpatialConfig (spatialTorus3D (b₁ * L'))) ℝ
        (MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance) _ (fun U => g_obs U) :=
      (measurable_fiberCondMean E f).comp (comap_measurable (spatialBlockMap b₁ L'))
    exact hm.stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁ (f.integrable π)
    (fun s _ _ => (g_obs.integrable π).integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
  intro s hs _
  rcases hs with ⟨G_c, hG_c, rfl⟩
  rw [groundStateMeasure_setIntegral_disintegration E hG_c f,
    groundStateMeasure_setIntegral_disintegration E hG_c g_obs]
  refine setIntegral_congr_fun hG_c fun W _ => ?_
  unfold fiberCondMean
  have hconst : (fun u_free => g_obs (fiberCoordEquiv b₁ L' (W, u_free))) =
      fun _ => fiberCondMean E f W := by
    ext u_free
    change fiberCondMean E f (spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free))) = _
    rw [spatialBlockMap_fiberCoordEquiv]
  rw [hconst, integral_const, probReal_univ, one_smul]
  rfl

/-- **Exact Law-of-Total-Variance Identification of the First Scale Increment:**
For any measurable coarse set `G_c`,
`∫ U in Φ₁⁻¹' G_c, (f U - π[f | Φ₁] U)² dπ = ∫ W in G_c, centeredVar (fiberCondLaw E W) (u_free ↦ f (fiberCoordEquiv (W, u_free))) ∂(coarseMarginalLaw E)`. -/
theorem firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * L')) β)
    {G_c : Set (SpatialConfig (spatialTorus3D L'))} (hG_c : MeasurableSet G_c)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L')))) :
    ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c,
        (f U - (groundStateMeasure E)[fun V => f V |
          MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance] U) ^ 2
        ∂(groundStateMeasure E) =
      ∫ W in G_c,
        centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ L' (W, u_free)))
        ∂(coarseMarginalLaw E) := by
  have hae := condExp_phi1_eq_fiberCondLaw_ae E f
  have hcongr : ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c,
        (f U - (groundStateMeasure E)[fun V => f V |
          MeasurableSpace.comap (spatialBlockMap b₁ L') inferInstance] U) ^ 2
        ∂(groundStateMeasure E) =
      ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c,
        (f U - fiberCondMean E f (spatialBlockMap b₁ L' U)) ^ 2
        ∂(groundStateMeasure E) := by
    refine setIntegral_congr_ae (hG_c.preimage (measurable_spatialBlockMap b₁ L')) ?_
    filter_upwards [hae] with U hU _
    rw [hU]
  rw [hcongr]
  have hM := f.bounded'.choose_spec
  have hmean_bd : ∀ W, |fiberCondMean E f W| ≤ f.bounded'.choose := by
    intro W
    unfold fiberCondMean
    calc |∫ u_free, f (fiberCoordEquiv b₁ L' (W, u_free)) ∂(fiberCondLaw E W)|
        ≤ ∫ u_free, |f (fiberCoordEquiv b₁ L' (W, u_free))| ∂(fiberCondLaw E W) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _u_free, f.bounded'.choose ∂(fiberCondLaw E W) := by
            refine integral_mono ?_ (integrable_const _) fun u_free => hM _
            refine Integrable.of_bound
              ((continuous_abs.measurable.comp (f.measurable'.comp ((fiberCoordEquiv b₁ L').measurable.comp
                (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
              f.bounded'.choose (Eventually.of_forall fun u_free => ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            exact hM _
      _ = f.bounded'.choose := by simp [probReal_univ]
  let sq_obs : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * L'))) :=
    { toFun := fun U => (f U - fiberCondMean E f (spatialBlockMap b₁ L' U)) ^ 2
      measurable' := (f.measurable'.sub
        ((measurable_fiberCondMean E f).comp (measurable_spatialBlockMap b₁ L'))).pow_const 2
      bounded' := by
        refine ⟨(2 * f.bounded'.choose) ^ 2, fun U => ?_⟩
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : |f U - fiberCondMean E f (spatialBlockMap b₁ L' U)| ≤ 2 * f.bounded'.choose := by
          calc |f U - fiberCondMean E f (spatialBlockMap b₁ L' U)|
              ≤ |f U| + |fiberCondMean E f (spatialBlockMap b₁ L' U)| := abs_sub _ _
            _ ≤ f.bounded'.choose + f.bounded'.choose := add_le_add (hM U) (hmean_bd _)
            _ = 2 * f.bounded'.choose := by ring
        nlinarith [sq_abs (f U - fiberCondMean E f (spatialBlockMap b₁ L' U)),
          abs_nonneg (f U - fiberCondMean E f (spatialBlockMap b₁ L' U))] }
  change ∫ U in (spatialBlockMap b₁ L') ⁻¹' G_c, sq_obs U ∂(groundStateMeasure E) = _
  rw [groundStateMeasure_setIntegral_disintegration E hG_c sq_obs]
  refine setIntegral_congr_fun hG_c fun W _ => ?_
  unfold fiberCondMean centeredVar
  congr 1
  ext u_free
  change (f (fiberCoordEquiv b₁ L' (W, u_free)) -
      fiberCondMean E f (spatialBlockMap b₁ L' (fiberCoordEquiv b₁ L' (W, u_free)))) ^ 2 = _
  rw [spatialBlockMap_fiberCoordEquiv]
  rfl

end VacuumDisintegration

-- ============================================================================
-- Section 4: First Fibre Poincaré Target under Normalized Stationary Law
-- ============================================================================

section FirstFibrePoincareTarget

variable {b₁ b₂ L₂ : ℕ} [NeZero b₁] [NeZero b₂] [NeZero L₂] {β : ℝ}

/-- **First Fibre Poincaré Target under the Normalized Stationary Law `fiberCondLaw E W`:**
Connects a pointwise fibre Poincaré bound on the normalized conditional vacuum law
`fiberCondLaw E W` (for every good coarse configuration `W ∈ G_c`) and a fibre-to-Doob
dissipation comparison directly to the first scale-increment coercivity bound
`∫_{Φ₁⁻¹ G_c} (f - π[f | Φ₁])² dπ ≤ (C_fib * C_loc_to_doob) * doobDissip E k f`.
Both the fibre Poincaré constant `C_fib` on `fiberCondLaw E W` and the fibre-to-Doob
comparison `C_loc_to_doob` remain explicitly open analytical targets. -/
theorem firstScale_coercivity_of_normalized_fiber_poincare
    (E : PrincipalEigenpair (spatialTorus3D (b₁ * (b₂ * L₂))) β)
    (k : ℕ)
    {G_c : Set (SpatialConfig (spatialTorus3D (b₂ * L₂)))} (hG_c : MeasurableSet G_c)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (b₁ * (b₂ * L₂)))))
    (E_fib : SpatialConfig (spatialTorus3D (b₂ * L₂)) → ℝ)
    (hE_fib_int : IntegrableOn E_fib G_c (coarseMarginalLaw E))
    {C_fib C_loc_to_doob : ℝ} (hC_fib : 0 ≤ C_fib)
    (hFiberPoincare : ∀ W ∈ G_c,
      centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ≤
        C_fib * E_fib W)
    (hDissipCmp : ∫ W in G_c, E_fib W ∂(coarseMarginalLaw E) ≤
      C_loc_to_doob * doobDissip E k f) :
    ∫ U in (phi1 b₁ b₂ L₂) ⁻¹' G_c,
        (f U - (groundStateMeasure E)[fun V => f V | twoScaleFiltration b₁ b₂ L₂ 1] U) ^ 2
        ∂(groundStateMeasure E) ≤
      (C_fib * C_loc_to_doob) * doobDissip E k f := by
  have hvar_eq := firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar E hG_c f
  have hvar_int : IntegrableOn (fun W =>
      centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))))
      G_c (coarseMarginalLaw E) := by
    have hM := f.bounded'.choose_spec
    refine Integrable.mono' (integrableOn_const (C := (2 * f.bounded'.choose) ^ 2)
        (hs := measure_ne_top _ _)) ?_ ?_
    · -- Measurability via `firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar` integrand
      have hsq : Measurable (fun W =>
          ∫ u_free, (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) - fiberCondMean E f W) ^ 2
            ∂(fiberCondLaw E W)) := by
        have hrew : (fun W =>
            ∫ u_free, (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) - fiberCondMean E f W) ^ 2
              ∂(fiberCondLaw E W)) =
            fun W => (∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 *
                (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) - fiberCondMean E f W) ^ 2
                ∂(freeHaar b₁ (b₂ * L₂))) / coarseMarginalZ E W := by
          ext W
          unfold fiberCondLaw
          have hm_dens : Measurable (fun u_free =>
              ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W)) :=
            ((E.ψ0.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
              (measurable_const.prodMk measurable_id))).pow_const 2 |>.div_const _).ennreal_ofReal
          have hlt : ∀ᵐ u_free ∂(freeHaar b₁ (b₂ * L₂)),
              ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W) < ∞ :=
            Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
          rw [integral_withDensity_eq_integral_toReal_smul hm_dens hlt]
          have hpt : (fun u_free =>
              (ENNReal.ofReal ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 / coarseMarginalZ E W)).toReal •
                (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) - fiberCondMean E f W) ^ 2) =
              fun u_free => ((E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 *
                (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) - fiberCondMean E f W) ^ 2) /
                coarseMarginalZ E W := by
            ext u_free
            rw [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (coarseMarginalZ_pos E W).le)]
            ring
          rw [hpt, integral_div]
        rw [hrew]
        have hnum_m : Measurable (fun W =>
            ∫ u_free, (E.ψ0 (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))) ^ 2 *
              (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) - fiberCondMean E f W) ^ 2
              ∂(freeHaar b₁ (b₂ * L₂))) :=
          (((E.ψ0.measurable'.comp (fiberCoordEquiv b₁ (b₂ * L₂)).measurable).pow_const 2).mul
            (((f.measurable'.comp (fiberCoordEquiv b₁ (b₂ * L₂)).measurable).sub
              ((measurable_fiberCondMean E f).comp measurable_fst)).pow_const 2)).stronglyMeasurable.integral_prod_right.measurable
        exact hnum_m.div (measurable_coarseMarginalZ E)
      exact hsq.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hG_c] with W _
      rw [Real.norm_of_nonneg (centeredVar_nonneg _ _)]
      unfold centeredVar
      have hmean_bd : |∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)| ≤ f.bounded'.choose := by
        calc |∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)|
            ≤ ∫ y, |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y))| ∂(fiberCondLaw E W) :=
                abs_integral_le_integral_abs
          _ ≤ ∫ _y, f.bounded'.choose ∂(fiberCondLaw E W) := by
                refine integral_mono ?_ (integrable_const _) fun y => hM _
                refine Integrable.of_bound
                  ((continuous_abs.measurable.comp (f.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
                    (measurable_const.prodMk measurable_id)))).aestronglyMeasurable)
                  f.bounded'.choose (Eventually.of_forall fun y => ?_)
                rw [Real.norm_of_nonneg (abs_nonneg _)]
                exact hM _
          _ = f.bounded'.choose := by simp [probReal_univ]
      calc ∫ u_free, (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
              ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)) ^ 2
              ∂(fiberCondLaw E W)
          ≤ ∫ _u_free, (2 * f.bounded'.choose) ^ 2 ∂(fiberCondLaw E W) := by
              refine integral_mono ?_ (integrable_const _) fun u_free => ?_
              · refine Integrable.of_bound
                  (((f.measurable'.comp ((fiberCoordEquiv b₁ (b₂ * L₂)).measurable.comp
                    (measurable_const.prodMk measurable_id))).sub measurable_const).pow_const 2).aestronglyMeasurable
                  ((2 * f.bounded'.choose) ^ 2) (Eventually.of_forall fun u_free => ?_)
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have h1 : |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                    ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)| ≤
                    2 * f.bounded'.choose := by
                  calc _ ≤ |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))| +
                        |∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)| := abs_sub _ _
                    _ ≤ f.bounded'.choose + f.bounded'.choose := add_le_add (hM _) hmean_bd
                    _ = 2 * f.bounded'.choose := by ring
                nlinarith [sq_abs (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                    ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)),
                  abs_nonneg (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                    ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W))]
              · have h1 : |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                    ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)| ≤
                    2 * f.bounded'.choose := by
                  calc _ ≤ |f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free))| +
                        |∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)| := abs_sub _ _
                    _ ≤ f.bounded'.choose + f.bounded'.choose := add_le_add (hM _) hmean_bd
                    _ = 2 * f.bounded'.choose := by ring
                nlinarith [sq_abs (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                    ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W)),
                  abs_nonneg (f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)) -
                    ∫ y, f (fiberCoordEquiv b₁ (b₂ * L₂) (W, y)) ∂(fiberCondLaw E W))]
        _ = (2 * f.bounded'.choose) ^ 2 := by simp [probReal_univ]
  have hpoinc_int : ∫ W in G_c,
        centeredVar (fiberCondLaw E W) (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))
        ∂(coarseMarginalLaw E) ≤
      C_fib * ∫ W in G_c, E_fib W ∂(coarseMarginalLaw E) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hvar_int (hE_fib_int.const_mul C_fib) hG_c hFiberPoincare
  change ∫ U in (spatialBlockMap b₁ (b₂ * L₂)) ⁻¹' G_c,
      (f U - (groundStateMeasure E)[fun V => f V |
        MeasurableSpace.comap (spatialBlockMap b₁ (b₂ * L₂)) inferInstance] U) ^ 2
      ∂(groundStateMeasure E) ≤ _
  rw [hvar_eq]
  exact hpoinc_int.trans
    (by calc C_fib * ∫ W in G_c, E_fib W ∂(coarseMarginalLaw E)
          ≤ C_fib * (C_loc_to_doob * doobDissip E k f) :=
              mul_le_mul_of_nonneg_left hDissipCmp hC_fib
        _ = (C_fib * C_loc_to_doob) * doobDissip E k f := by ring)

end FirstFibrePoincareTarget

#print axioms spatialBlockMap_fiberCoordEquiv
#print axioms fiberCoordEquiv_symm_fst
#print axioms measurePreserving_leftTranslate
#print axioms measurePreserving_fiberShear
#print axioms measurePreserving_fiberCoordEquiv
#print axioms integral_sliceHaar_eq_fiberCoord
#print axioms groundStateMeasure_setIntegral_disintegration
#print axioms groundStateMeasure_disintegration_eq
#print axioms condExp_phi1_eq_fiberCondLaw_ae
#print axioms firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar
#print axioms firstScale_coercivity_of_normalized_fiber_poincare

end

end MathIR.YM.SU2StraightLinkFiberDisintegration
