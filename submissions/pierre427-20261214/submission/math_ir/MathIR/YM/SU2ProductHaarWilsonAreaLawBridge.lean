/-
  MathIR/YM/SU2ProductHaarWilsonAreaLawBridge.lean
  ------------------------------------------------
  Actual Product-Haar Measure on `L → SU(2)`, Exact Local Gauge Invariance of
  the Physical Finite-Volume `SU(2)` Wilson Measure, Constructive Elitzur's
  Theorem (Single-Link and Open-Path), and Exact Independent-Plaquette
  Factorization & Area-Law Exponential Decay (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorry`, zero warnings, standard axioms only).

  Constructive Yang–Mills Wave (Categories C & D):
  1. **Direct Bridge from Continuous `SU(2)` Haar Measure `su2Haar` to `SU2`:**
     - Explicit group isomorphism `su2MatToSU2 : SU2Mat → SU2` with inverse
       `su2ToSU2Mat : SU2 → SU2Mat` preserving multiplication and half-trace.
     - Transports `SU2HaarWeylPushforward.su2Haar` to `su2HaarOnSU2 : Measure SU2`,
       proving `IsProbabilityMeasure su2HaarOnSU2`, exact left- and right-invariance,
       and exact Weyl semicircle pushforward
       `Measure.map SU2.halfTr su2HaarOnSU2 = weylSemicircleMeasure`.
  2. **Product-Haar Measure on `L → SU2` & Exact Local Gauge Invariance:**
     - For any finite link type `L` and any left- and right-invariant Borel
       probability measure `μH` on `SU2` (instantiated directly on `su2HaarOnSU2`),
       defines `prodHaar L μH := Measure.pi (fun _ : L => μH)`.
     - Proves `isProbabilityMeasure_prodHaar`, `prodHaar_gauge_invariant`,
       `wilsonMeasure_gauge_invariant`, and `wilsonExpect_gauge_invariant`
       for arbitrary local gauge transformations `g : V → SU2`.
  3. **Constructive Proof of Elitzur's Theorem on the Physical Wilson Measure:**
     - Defines the central element `SU2.negOne = -I ∈ Z(SU(2))` and single-vertex
       central gauge flip `centralFlip v0`.
     - Proves `elitzur_single_link_vanishes`: for every finite lattice, every
       plaquette set `P`, every coupling `β : ℝ`, and every non-self-loop link `l0`,
       `wilsonExpect (prodHaar L μH) β P (fun U => SU2.halfTr (U l0)) = 0`.
     - Proves `elitzur_open_path_vanishes`: for every contiguous open lattice path
       `γ` with distinct endpoints `x ≠ y`,
       `wilsonExpect (prodHaar L μH) β P (fun U => SU2.halfTr (pathHolonomy U γ)) = 0`.
     - Instantiates both directly on `su2HaarOnSU2`.
  4. **Exact Independent-Plaquette Factorization & Area-Law Exponential Decay:**
     - Proves exact partition-function factorization `indepPlaqZ A μH β = (singlePlaqZ μH β) ^ A`
       and Wilson-loop area-law expectation
       `indepPlaqExpect A μH β (fun U => ∏ i : Fin A, SU2.halfTr (U i)) = (singlePlaqU1 μH β) ^ A`,
       hence `|E[∏ halfTr]| = |u₁(β)|^A`.
     - Lifts this directly to `A` genuine link-disjoint 4-link plaquettes on the
       actual `wilsonZ` / `wilsonExpect` (`wilsonZ_disjointPlaqs_eq_pow`,
       `wilsonExpect_disjointPlaqs_prod_eq_pow`), and evaluates `u₁(β)` on
       `su2HaarOnSU2` as the exact physical `SU(2)` character ratio
       `s3Moment β 1 / s3Moment β 0` with strict exponential decay `|u₁(β)| < 1`
       for every finite `β : ℝ`.

  `what_it_does_not_establish`:
  - Exact area-law factorization in Section 4 applies to link-disjoint (or
    tree-gauge reduced 2D/independent) plaquettes, not to coupled 4D plaquettes
    with shared links at arbitrary `β` (which requires cluster/polymer expansion
    at strong coupling or continuum RG at weak coupling).
  - Does not establish the 4D continuum Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge
import MathIR.YM.SU2HaarWeylPushforwardBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal Matrix
open MeasureTheory Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.ContinuousS3IntegralBridge
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2HaarWeylPushforward

namespace MathIR.YM.SU2ProductHaarWilsonAreaLaw

-- ============================================================================
-- Section 0: Group Isomorphism `SU2Mat ≃ SU2` & Continuous Haar `su2HaarOnSU2`
-- ============================================================================

/-- Forward map `SU2Mat → SU2` matching the Cayley–Klein coordinates of `SU2.toMat2`. -/
def su2MatToSU2 (U : SU2Mat) : SU2 where
  a0 := (U.val 0 0).re
  a1 := (U.val 0 1).im
  a2 := (U.val 0 1).re
  a3 := (U.val 0 0).im
  norm_sq := by
    have h := (su2ToS3 U).2
    unfold sqNorm4 su2ToS3 at h
    dsimp at h
    linarith

/-- Inverse map `SU2 → SU2Mat` packaging `SU2.toMat2 q` as an `SU2Mat`. -/
def su2ToSU2Mat (q : SU2) : SU2Mat :=
  s3ToSU2 ⟨![q.a0, q.a3, q.a2, q.a1], by
    unfold sqNorm4
    dsimp
    linarith [q.norm_sq]⟩

lemma su2ToSU2Mat_val (q : SU2) : (su2ToSU2Mat q).val = SU2.toMat2 q := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [su2ToSU2Mat, s3ToSU2, SU2.toMat2]

lemma su2MatToSU2_left_inv (U : SU2Mat) : su2ToSU2Mat (su2MatToSU2 U) = U := by
  have h := su2ToS3Homeomorph.left_inv U
  change s3ToSU2 (su2ToS3 U) = U at h
  rw [← h]
  ext r c
  fin_cases r <;> fin_cases c <;>
    apply Complex.ext <;>
    simp [su2ToSU2Mat, su2MatToSU2, s3ToSU2, su2ToS3]

lemma su2MatToSU2_right_inv (q : SU2) : su2MatToSU2 (su2ToSU2Mat q) = q := by
  ext <;> simp [su2MatToSU2, su2ToSU2Mat, s3ToSU2]

theorem su2ToSU2Mat_mul (p q : SU2) :
    su2ToSU2Mat (SU2.mul p q) = su2ToSU2Mat p * su2ToSU2Mat q := by
  ext r c
  change (su2ToSU2Mat (SU2.mul p q)).val r c = ((su2ToSU2Mat p).val * (su2ToSU2Mat q).val) r c
  rw [su2ToSU2Mat_val, su2ToSU2Mat_val, su2ToSU2Mat_val, SU2.toMat2_mul]

theorem su2MatToSU2_mul (U V : SU2Mat) :
    su2MatToSU2 (U * V) = SU2.mul (su2MatToSU2 U) (su2MatToSU2 V) := by
  have h := congrArg su2MatToSU2 (su2ToSU2Mat_mul (su2MatToSU2 U) (su2MatToSU2 V))
  rw [su2MatToSU2_left_inv, su2MatToSU2_left_inv, su2MatToSU2_right_inv] at h
  exact h.symm

theorem halfTr_su2MatToSU2 (U : SU2Mat) :
    SU2.halfTr (su2MatToSU2 U) = halfReTr U := by
  rw [halfReTr_eq_coord0]
  rfl

lemma measurable_su2MatToSU2 : Measurable su2MatToSU2 := by
  have hcomp : SU2.toVec4 ∘ su2MatToSU2 =
      fun U : SU2Mat => ![(U.val 0 0).re, (U.val 0 1).im, (U.val 0 1).re, (U.val 0 0).im] := by
    funext U; simp [SU2.toVec4, su2MatToSU2]
  have hcont : Continuous (SU2.toVec4 ∘ su2MatToSU2) := by
    rw [hcomp]
    refine continuous_pi fun i => ?_
    have hval : Continuous (fun U : SU2Mat => U.val) := continuous_induced_dom
    fin_cases i
    · exact Complex.continuous_re.comp ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hval))
    · exact Complex.continuous_im.comp ((continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hval))
    · exact Complex.continuous_re.comp ((continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hval))
    · exact Complex.continuous_im.comp ((continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hval))
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap su2MatToSU2 (MeasurableSpace.comap SU2.toVec4 inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact hcont.measurable

/-- Canonical normalized Haar probability measure on `SU2`, transported directly from
    `SU2HaarWeylPushforward.su2Haar` along the group isomorphism `su2MatToSU2`. -/
noncomputable def su2HaarOnSU2 : Measure SU2 :=
  Measure.map su2MatToSU2 su2Haar

instance isProbabilityMeasure_su2HaarOnSU2 : IsProbabilityMeasure su2HaarOnSU2 :=
  Measure.isProbabilityMeasure_map measurable_su2MatToSU2.aemeasurable

lemma measurable_mul_left (g : SU2) : Measurable (SU2.mul g) :=
  SU2.measurable_mul.comp (measurable_const.prodMk measurable_id)

lemma measurable_mul_right (g : SU2) : Measurable (fun u => SU2.mul u g) :=
  SU2.measurable_mul.comp (measurable_id.prodMk measurable_const)

/-- Exact left-invariance of `su2HaarOnSU2`. -/
theorem su2HaarOnSU2_mul_left_invariant (g : SU2) :
    Measure.map (SU2.mul g) su2HaarOnSU2 = su2HaarOnSU2 := by
  unfold su2HaarOnSU2
  rw [Measure.map_map (measurable_mul_left g) measurable_su2MatToSU2]
  have hcomp : SU2.mul g ∘ su2MatToSU2 = su2MatToSU2 ∘ (fun U : SU2Mat => su2ToSU2Mat g * U) := by
    funext U
    simp only [Function.comp_apply]
    rw [su2MatToSU2_mul, su2MatToSU2_right_inv]
  rw [hcomp, ← Measure.map_map measurable_su2MatToSU2 (continuous_const_mul (su2ToSU2Mat g)).measurable]
  rw [MeasureTheory.map_mul_left_eq_self su2Haar (su2ToSU2Mat g)]

/-- Exact right-invariance of `su2HaarOnSU2`. -/
theorem su2HaarOnSU2_mul_right_invariant (g : SU2) :
    Measure.map (fun u => SU2.mul u g) su2HaarOnSU2 = su2HaarOnSU2 := by
  unfold su2HaarOnSU2
  rw [Measure.map_map (measurable_mul_right g) measurable_su2MatToSU2]
  have hcomp : (fun u => SU2.mul u g) ∘ su2MatToSU2 =
      su2MatToSU2 ∘ (fun U : SU2Mat => U * su2ToSU2Mat g) := by
    funext U
    simp only [Function.comp_apply]
    rw [su2MatToSU2_mul, su2MatToSU2_right_inv]
  rw [hcomp, ← Measure.map_map measurable_su2MatToSU2 (continuous_mul_const (su2ToSU2Mat g)).measurable]
  rw [MeasureTheory.map_mul_right_eq_self su2Haar (su2ToSU2Mat g)]

/-- Exact Weyl semicircle pushforward of `SU2.halfTr` under `su2HaarOnSU2`. -/
theorem map_halfTr_su2HaarOnSU2 :
    Measure.map SU2.halfTr su2HaarOnSU2 = weylSemicircleMeasure := by
  unfold su2HaarOnSU2
  rw [Measure.map_map SU2.measurable_halfTr measurable_su2MatToSU2]
  have hcomp : SU2.halfTr ∘ su2MatToSU2 = halfReTr := by
    funext U; exact halfTr_su2MatToSU2 U
  rw [hcomp, map_halfReTr_su2Haar]

/-- Exact Weyl semicircle integration formula on `su2HaarOnSU2`. -/
theorem su2HaarOnSU2_integral_halfTr_eq_semicircle {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ u, f (SU2.halfTr u) ∂su2HaarOnSU2 =
      (2 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x * Real.sqrt (1 - x ^ 2) := by
  unfold su2HaarOnSU2
  have hfm : AEStronglyMeasurable (fun u : SU2 => f (SU2.halfTr u)) (Measure.map su2MatToSU2 su2Haar) :=
    (hf.measurable.comp SU2.measurable_halfTr).aestronglyMeasurable
  rw [integral_map measurable_su2MatToSU2.aemeasurable hfm]
  simp_rw [halfTr_su2MatToSU2]
  exact su2Haar_integral_halfReTr_eq_semicircle hf

-- ============================================================================
-- Section 1: Product-Haar Measure on `L → SU2` & Exact Local Gauge Invariance
-- ============================================================================

section ProductHaarGaugeInvariance

variable {V L : Type*} [Fintype L]

/-- Product-Haar measure `∏_{l ∈ L} dH(U_l)` on link configurations `L → SU2`. -/
noncomputable def prodHaar (L : Type*) [Fintype L] (μH : Measure SU2) : Measure (L → SU2) :=
  Measure.pi (fun _ : L => μH)

instance isProbabilityMeasure_prodHaar (μH : Measure SU2) [IsProbabilityMeasure μH] :
    IsProbabilityMeasure (prodHaar L μH) := by
  unfold prodHaar
  infer_instance

omit [Fintype L] in
lemma measurable_gaugeTransform (src dst : L → V) (g : V → SU2) :
    Measurable (gaugeTransform src dst g) := by
  refine measurable_pi_lambda _ fun l => ?_
  unfold gaugeTransform
  exact (measurable_mul_left (g (src l))).comp
    ((measurable_mul_right (SU2.inv (g (dst l)))).comp (measurable_pi_apply l))

/-- **Exact Local Gauge Invariance of the Product-Haar Measure:**
    For any left- and right-invariant probability measure `μH` on `SU2` and any local
    gauge transformation `g : V → SU2`, `Measure.map (gaugeTransform src dst g) (prodHaar L μH) = prodHaar L μH`. -/
theorem prodHaar_gauge_invariant (src dst : L → V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLeft : ∀ h : SU2, Measure.map (SU2.mul h) μH = μH)
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH)
    (g : V → SU2) :
    Measure.map (gaugeTransform src dst g) (prodHaar L μH) = prodHaar L μH := by
  let φ : L → SU2 → SU2 := fun l u => SU2.mul (g (src l)) (SU2.mul u (SU2.inv (g (dst l))))
  have hφ_meas : ∀ l : L, Measurable (φ l) := fun l =>
    (measurable_mul_left (g (src l))).comp (measurable_mul_right (SU2.inv (g (dst l))))
  have hφ_inv : ∀ l : L, Measure.map (φ l) μH = μH := fun l => by
    change Measure.map (SU2.mul (g (src l)) ∘ fun u => SU2.mul u (SU2.inv (g (dst l)))) μH = μH
    rw [← Measure.map_map (measurable_mul_left (g (src l)))
      (measurable_mul_right (SU2.inv (g (dst l)))), hRight, hLeft]
  have hmap := Measure.pi_map_pi (μ := fun _ : L => μH) (f := φ)
    (fun l => (hφ_meas l).aemeasurable)
  change Measure.map (fun U l => φ l (U l)) (Measure.pi (fun _ : L => μH)) =
    Measure.pi (fun _ : L => μH)
  rw [hmap]
  congr 1
  funext l
  exact hφ_inv l

/-- **Exact Local Gauge Invariance of the Physical Finite-Volume `SU(2)` Wilson Measure:**
    `Measure.map (gaugeTransform src dst g) (wilsonMeasure (prodHaar L μH) β P) = wilsonMeasure (prodHaar L μH) β P`. -/
theorem wilsonMeasure_gauge_invariant (src dst : L → V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLeft : ∀ h : SU2, Measure.map (SU2.mul h) μH = μH)
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH)
    (β : ℝ) (P : Finset (Plaq src dst)) (g : V → SU2) :
    Measure.map (gaugeTransform src dst g) (wilsonMeasure (prodHaar L μH) β P) =
      wilsonMeasure (prodHaar L μH) β P := by
  let T : (L → SU2) → (L → SU2) := gaugeTransform src dst g
  have hT_meas : Measurable T := measurable_gaugeTransform src dst g
  have hT_inv : Measure.map T (prodHaar L μH) = prodHaar L μH :=
    prodHaar_gauge_invariant src dst μH hLeft hRight g
  have hw_inv : ∀ U, wilsonWeight β P (T U) = wilsonWeight β P U := fun U => by
    unfold wilsonWeight
    rw [wilsonAction_gaugeTransform]
  ext s hs
  rw [Measure.map_apply hT_meas hs]
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [withDensity_apply _ (hT_meas hs), withDensity_apply _ hs]
  congr 1
  rw [← lintegral_indicator (hT_meas hs), ← lintegral_indicator hs]
  have hind : (T ⁻¹' s).indicator (fun U => ENNReal.ofReal (wilsonWeight β P U)) =
      fun U => s.indicator (fun V => ENNReal.ofReal (wilsonWeight β P V)) (T U) := by
    funext U
    by_cases hU : T U ∈ s
    · simp [hU, hw_inv U]
    · simp [hU]
  rw [hind]
  have hmeas_ind : Measurable (s.indicator (fun V => ENNReal.ofReal (wilsonWeight β P V))) :=
    (ENNReal.measurable_ofReal.comp (measurable_wilsonWeight β P)).indicator hs
  rw [← lintegral_map hmeas_ind hT_meas, hT_inv]

/-- **Exact Local Gauge Invariance of Physical Wilson Expectations:**
    For any measurable observable `f : (L → SU2) → ℝ` and any local gauge transformation `g : V → SU2`,
    `wilsonExpect (prodHaar L μH) β P (fun U => f (gaugeTransform src dst g U)) = wilsonExpect (prodHaar L μH) β P f`. -/
theorem wilsonExpect_gauge_invariant (src dst : L → V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLeft : ∀ h : SU2, Measure.map (SU2.mul h) μH = μH)
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH)
    (β : ℝ) (P : Finset (Plaq src dst)) (g : V → SU2)
    {f : (L → SU2) → ℝ} (hf : Measurable f) :
    wilsonExpect (prodHaar L μH) β P (fun U => f (gaugeTransform src dst g U)) =
      wilsonExpect (prodHaar L μH) β P f := by
  let T : (L → SU2) → (L → SU2) := gaugeTransform src dst g
  have hT_meas : Measurable T := measurable_gaugeTransform src dst g
  have hT_inv : Measure.map T (prodHaar L μH) = prodHaar L μH :=
    prodHaar_gauge_invariant src dst μH hLeft hRight g
  have hw_inv : ∀ U, wilsonWeight β P (T U) = wilsonWeight β P U := fun U => by
    unfold wilsonWeight
    rw [wilsonAction_gaugeTransform]
  unfold wilsonExpect
  congr 1
  have hfun : (fun U => f (T U) * wilsonWeight β P U) =
      fun U => (fun V => f V * wilsonWeight β P V) (T U) := by
    funext U
    dsimp only
    rw [hw_inv U]
  rw [hfun]
  have hfm : AEStronglyMeasurable (fun V => f V * wilsonWeight β P V) (Measure.map T (prodHaar L μH)) :=
    (hf.mul (measurable_wilsonWeight β P)).aestronglyMeasurable
  rw [← integral_map hT_meas.aemeasurable hfm, hT_inv]

/-- Direct instantiation of local gauge invariance on the actual continuous `SU(2)` product-Haar measure. -/
theorem wilsonMeasure_su2Haar_gauge_invariant (src dst : L → V)
    (β : ℝ) (P : Finset (Plaq src dst)) (g : V → SU2) :
    Measure.map (gaugeTransform src dst g) (wilsonMeasure (prodHaar L su2HaarOnSU2) β P) =
      wilsonMeasure (prodHaar L su2HaarOnSU2) β P :=
  wilsonMeasure_gauge_invariant src dst su2HaarOnSU2
    su2HaarOnSU2_mul_left_invariant su2HaarOnSU2_mul_right_invariant β P g

/-- Direct instantiation of expectation gauge invariance on `su2HaarOnSU2`. -/
theorem wilsonExpect_su2Haar_gauge_invariant (src dst : L → V)
    (β : ℝ) (P : Finset (Plaq src dst)) (g : V → SU2)
    {f : (L → SU2) → ℝ} (hf : Measurable f) :
    wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => f (gaugeTransform src dst g U)) =
      wilsonExpect (prodHaar L su2HaarOnSU2) β P f :=
  wilsonExpect_gauge_invariant src dst su2HaarOnSU2
    su2HaarOnSU2_mul_left_invariant su2HaarOnSU2_mul_right_invariant β P g hf

end ProductHaarGaugeInvariance

-- ============================================================================
-- Section 2: Constructive Proof of Elitzur's Theorem on `wilsonMeasure`
-- ============================================================================

section ElitzurTheorem

/-- Central element `-I ∈ Z(SU(2))`. -/
def negOne : SU2 := ⟨-1, 0, 0, 0, by norm_num⟩

theorem mul_negOne_comm (u : SU2) : SU2.mul negOne u = SU2.mul u negOne := by
  ext <;> simp [SU2.mul, negOne]

theorem halfTr_negOne_mul (u : SU2) : SU2.halfTr (SU2.mul negOne u) = -SU2.halfTr u := by
  simp [SU2.halfTr, SU2.mul, negOne]

theorem halfTr_mul_negOne (u : SU2) : SU2.halfTr (SU2.mul u negOne) = -SU2.halfTr u := by
  rw [← mul_negOne_comm, halfTr_negOne_mul]

theorem inv_negOne : SU2.inv negOne = negOne := by
  ext <;> simp [SU2.inv, negOne]

theorem inv_one : SU2.inv SU2.one = SU2.one := by
  ext <;> simp [SU2.inv, SU2.one]

/-- Single-vertex central `ℤ₂` gauge transformation flipping only vertex `v0` by `-I ∈ Z(SU(2))`. -/
def centralFlip {V : Type*} [DecidableEq V] (v0 : V) (v : V) : SU2 :=
  if v = v0 then negOne else SU2.one

variable {V L : Type*} [DecidableEq V] [Fintype L]

omit [Fintype L] in
lemma gaugeTransform_centralFlip_link (src dst : L → V) (l0 : L) (hne : src l0 ≠ dst l0)
    (U : L → SU2) :
    gaugeTransform src dst (centralFlip (src l0)) U l0 = SU2.mul negOne (U l0) := by
  unfold gaugeTransform centralFlip
  have hdst : dst l0 ≠ src l0 := hne.symm
  simp only [↓reduceIte, hdst, inv_one, SU2.mul_one]

/-- **Constructive Elitzur's Theorem (Single Link):**
    On EVERY finite lattice `(V, L, src, dst)`, for EVERY plaquette set `P`, EVERY coupling `β : ℝ`,
    EVERY left- and right-invariant probability measure `μH` on `SU2`, and EVERY non-self-loop link `l0`
    (`src l0 ≠ dst l0`), the gauge-noninvariant single-link expectation vanishes identically:
    `⟨(1/2) Re Tr(U_{l0})⟩_{β,P} = 0`. -/
theorem elitzur_single_link_vanishes (src dst : L → V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLeft : ∀ h : SU2, Measure.map (SU2.mul h) μH = μH)
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH)
    (β : ℝ) (P : Finset (Plaq src dst)) (l0 : L) (hne : src l0 ≠ dst l0) :
    wilsonExpect (prodHaar L μH) β P (fun U => SU2.halfTr (U l0)) = 0 := by
  have hmeas : Measurable (fun U : L → SU2 => SU2.halfTr (U l0)) :=
    SU2.measurable_halfTr.comp (measurable_pi_apply l0)
  have hinv := wilsonExpect_gauge_invariant src dst μH hLeft hRight β P
    (centralFlip (src l0)) hmeas
  have hflip : (fun U : L → SU2 => SU2.halfTr (gaugeTransform src dst (centralFlip (src l0)) U l0)) =
      fun U => -(SU2.halfTr (U l0)) := by
    funext U
    rw [gaugeTransform_centralFlip_link src dst l0 hne U, halfTr_negOne_mul]
  rw [hflip] at hinv
  have hneg : wilsonExpect (prodHaar L μH) β P (fun U => -(SU2.halfTr (U l0))) =
      -wilsonExpect (prodHaar L μH) β P (fun U => SU2.halfTr (U l0)) := by
    unfold wilsonExpect
    simp only [neg_mul, integral_neg, mul_neg]
  rw [hneg] at hinv
  linarith

/-- Ordered holonomy of a finite list of oriented links `γ` under gauge field `U`. -/
def pathHolonomy {src dst : L → V} (U : L → SU2) : List (OrientedLink src dst) → SU2
  | [] => SU2.one
  | e :: rest => SU2.mul (e.eval U) (pathHolonomy U rest)

/-- Contiguous oriented lattice path predicate from vertex `x` to vertex `y`. -/
inductive IsPath {src dst : L → V} : V → V → List (OrientedLink src dst) → Prop
  | nil (x : V) : IsPath x x []
  | cons {x y : V} (e : OrientedLink src dst) (rest : List (OrientedLink src dst))
      (hstart : e.startV = x) (hrest : IsPath e.endV y rest) :
      IsPath x y (e :: rest)

omit [DecidableEq V] [Fintype L] in
lemma measurable_pathHolonomy {src dst : L → V} (γ : List (OrientedLink src dst)) :
    Measurable (fun U : L → SU2 => pathHolonomy U γ) := by
  induction γ with
  | nil => exact measurable_const
  | cons e rest ih =>
    unfold pathHolonomy
    exact SU2.measurable_mul.comp (e.measurable_eval.prodMk ih)

omit [DecidableEq V] [Fintype L] in
/-- **Exact Local Gauge Covariance of Open Lattice Path Holonomy:**
    For any contiguous path `γ` from `x` to `y`,
    `U_γ(g · U) = g(x) U_γ(U) g(y)⁻¹`. -/
theorem pathHolonomy_gaugeTransform {src dst : L → V} (g : V → SU2) (U : L → SU2)
    {x y : V} {γ : List (OrientedLink src dst)} (hγ : IsPath x y γ) :
    pathHolonomy (gaugeTransform src dst g U) γ =
      SU2.mul (g x) (SU2.mul (pathHolonomy U γ) (SU2.inv (g y))) := by
  induction hγ with
  | nil x =>
    simp [pathHolonomy, SU2.one_mul, SU2.mul_inv_cancel]
  | cons e rest hstart hrest ih =>
    unfold pathHolonomy
    rw [eval_gaugeTransform, ih, hstart]
    simp only [SU2.mul_assoc]
    have hc : ∀ z : SU2, SU2.mul (SU2.inv (g e.endV)) (SU2.mul (g e.endV) z) = z := fun z => by
      rw [← SU2.mul_assoc, SU2.inv_mul_cancel, SU2.one_mul]
    rw [hc]

/-- **Constructive Elitzur's Theorem (General Open Wilson Line):**
    For EVERY finite lattice `(V, L, src, dst)`, EVERY plaquette set `P`, EVERY coupling `β : ℝ`,
    EVERY left- and right-invariant probability measure `μH` on `SU2`, and EVERY contiguous open
    lattice path `γ` with distinct endpoints `x ≠ y`, the open Wilson line expectation vanishes
    identically: `⟨(1/2) Re Tr(U_γ)⟩_{β,P} = 0`. -/
theorem elitzur_open_path_vanishes (src dst : L → V)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hLeft : ∀ h : SU2, Measure.map (SU2.mul h) μH = μH)
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH)
    (β : ℝ) (P : Finset (Plaq src dst))
    {x y : V} (hxy : x ≠ y) {γ : List (OrientedLink src dst)} (hγ : IsPath x y γ) :
    wilsonExpect (prodHaar L μH) β P (fun U => SU2.halfTr (pathHolonomy U γ)) = 0 := by
  have hmeas : Measurable (fun U : L → SU2 => SU2.halfTr (pathHolonomy U γ)) :=
    SU2.measurable_halfTr.comp (measurable_pathHolonomy γ)
  have hinv := wilsonExpect_gauge_invariant src dst μH hLeft hRight β P (centralFlip x) hmeas
  have hflip :
      (fun U : L → SU2 => SU2.halfTr (pathHolonomy (gaugeTransform src dst (centralFlip x) U) γ)) =
        fun U => -(SU2.halfTr (pathHolonomy U γ)) := by
    funext U
    rw [pathHolonomy_gaugeTransform (centralFlip x) U hγ]
    unfold centralFlip
    have hyx : y ≠ x := hxy.symm
    simp only [↓reduceIte, hyx, inv_one, SU2.mul_one, halfTr_negOne_mul]
  rw [hflip] at hinv
  have hneg : wilsonExpect (prodHaar L μH) β P (fun U => -(SU2.halfTr (pathHolonomy U γ))) =
      -wilsonExpect (prodHaar L μH) β P (fun U => SU2.halfTr (pathHolonomy U γ)) := by
    unfold wilsonExpect
    simp only [neg_mul, integral_neg, mul_neg]
  rw [hneg] at hinv
  linarith

/-- Direct instantiation of single-link Elitzur's theorem on `su2HaarOnSU2`. -/
theorem elitzur_single_link_vanishes_su2Haar (src dst : L → V)
    (β : ℝ) (P : Finset (Plaq src dst)) (l0 : L) (hne : src l0 ≠ dst l0) :
    wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => SU2.halfTr (U l0)) = 0 :=
  elitzur_single_link_vanishes src dst su2HaarOnSU2
    su2HaarOnSU2_mul_left_invariant su2HaarOnSU2_mul_right_invariant β P l0 hne

/-- Direct instantiation of open-path Elitzur's theorem on `su2HaarOnSU2`. -/
theorem elitzur_open_path_vanishes_su2Haar (src dst : L → V)
    (β : ℝ) (P : Finset (Plaq src dst))
    {x y : V} (hxy : x ≠ y) {γ : List (OrientedLink src dst)} (hγ : IsPath x y γ) :
    wilsonExpect (prodHaar L su2HaarOnSU2) β P (fun U => SU2.halfTr (pathHolonomy U γ)) = 0 :=
  elitzur_open_path_vanishes src dst su2HaarOnSU2
    su2HaarOnSU2_mul_left_invariant su2HaarOnSU2_mul_right_invariant β P hxy hγ

end ElitzurTheorem

-- ============================================================================
-- Section 3: Exact Independent-Plaquette Factorization & Area-Law Decay
-- ============================================================================

section IndependentPlaquetteAreaLaw

/-- Single-plaquette partition function `z(β) = ∫ exp(β * halfTr u) dμH(u)`. -/
noncomputable def singlePlaqZ (μH : Measure SU2) (β : ℝ) : ℝ :=
  ∫ u, Real.exp (β * SU2.halfTr u) ∂μH

/-- Single-plaquette half-trace numerator `∫ halfTr u * exp(β * halfTr u) dμH(u)`. -/
noncomputable def singlePlaqHalfTrNum (μH : Measure SU2) (β : ℝ) : ℝ :=
  ∫ u, SU2.halfTr u * Real.exp (β * SU2.halfTr u) ∂μH

/-- Single-plaquette character ratio `u₁(β) = (∫ halfTr u * exp(β * halfTr u) dμH) / (∫ exp(β * halfTr u) dμH)`. -/
noncomputable def singlePlaqU1 (μH : Measure SU2) (β : ℝ) : ℝ :=
  singlePlaqHalfTrNum μH β / singlePlaqZ μH β

/-- Action of `A` independent (tree-gauge reduced) plaquette variables `U : Fin A → SU2`. -/
def indepPlaqAction (A : ℕ) (U : Fin A → SU2) : ℝ :=
  ∑ i : Fin A, SU2.halfTr (U i)

/-- Boltzmann weight of `A` independent plaquettes `exp(β * ∑_i halfTr(U_i))`. -/
noncomputable def indepPlaqWeight (A : ℕ) (β : ℝ) (U : Fin A → SU2) : ℝ :=
  Real.exp (β * indepPlaqAction A U)

/-- Partition function `Z(β, A) = ∫ exp(β * ∑_i halfTr(U_i)) d(∏_i μH)`. -/
noncomputable def indepPlaqZ (A : ℕ) (μH : Measure SU2) (β : ℝ) : ℝ :=
  ∫ U, indepPlaqWeight A β U ∂(prodHaar (Fin A) μH)

/-- Expectation of observable `f` on `A` independent plaquettes. -/
noncomputable def indepPlaqExpect (A : ℕ) (μH : Measure SU2) (β : ℝ)
    (f : (Fin A → SU2) → ℝ) : ℝ :=
  (indepPlaqZ A μH β)⁻¹ * ∫ U, f U * indepPlaqWeight A β U ∂(prodHaar (Fin A) μH)

lemma indepPlaqWeight_eq_prod (A : ℕ) (β : ℝ) (U : Fin A → SU2) :
    indepPlaqWeight A β U = ∏ i : Fin A, Real.exp (β * SU2.halfTr (U i)) := by
  unfold indepPlaqWeight indepPlaqAction
  rw [Finset.mul_sum, Real.exp_sum]

lemma integrable_exp_halfTr (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    Integrable (fun u : SU2 => Real.exp (β * SU2.halfTr u)) μH := by
  have hmeas : Measurable (fun u : SU2 => Real.exp (β * SU2.halfTr u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_halfTr)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp |β|)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hle : |β * SU2.halfTr u| ≤ |β| := by
    rw [abs_mul]
    calc
      |β| * |SU2.halfTr u| ≤ |β| * 1 :=
        mul_le_mul_of_nonneg_left (SU2.abs_halfTr_le_one u) (abs_nonneg β)
      _ = |β| := mul_one _
  exact (abs_le.mp hle).2

lemma integrable_halfTr_mul_exp (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    Integrable (fun u : SU2 => SU2.halfTr u * Real.exp (β * SU2.halfTr u)) μH := by
  have hmeas : Measurable (fun u : SU2 => SU2.halfTr u * Real.exp (β * SU2.halfTr u)) :=
    SU2.measurable_halfTr.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_halfTr))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp |β|)
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hle : |β * SU2.halfTr u| ≤ |β| := by
    rw [abs_mul]
    calc
      |β| * |SU2.halfTr u| ≤ |β| * 1 :=
        mul_le_mul_of_nonneg_left (SU2.abs_halfTr_le_one u) (abs_nonneg β)
      _ = |β| := mul_one _
  calc
    |SU2.halfTr u| * Real.exp (β * SU2.halfTr u)
      ≤ 1 * Real.exp (β * SU2.halfTr u) :=
        mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one u) (Real.exp_pos _).le
    _ = Real.exp (β * SU2.halfTr u) := one_mul _
    _ ≤ Real.exp |β| := Real.exp_le_exp.mpr (abs_le.mp hle).2

/-- Strict positivity of the single-plaquette partition function `0 < singlePlaqZ μH β`. -/
theorem singlePlaqZ_pos (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    0 < singlePlaqZ μH β := by
  have hlo : Real.exp (-|β|) ≤ singlePlaqZ μH β := by
    unfold singlePlaqZ
    have hconst : ∫ _u, Real.exp (-|β|) ∂μH = Real.exp (-|β|) := by simp
    rw [← hconst]
    refine integral_mono (integrable_const _) (integrable_exp_halfTr μH β) fun u => ?_
    apply Real.exp_le_exp.mpr
    have hle : |β * SU2.halfTr u| ≤ |β| := by
      rw [abs_mul]
      calc
        |β| * |SU2.halfTr u| ≤ |β| * 1 :=
          mul_le_mul_of_nonneg_left (SU2.abs_halfTr_le_one u) (abs_nonneg β)
        _ = |β| := mul_one _
    exact (abs_le.mp hle).1
  exact lt_of_lt_of_le (Real.exp_pos _) hlo

/-- Uniform bound `|singlePlaqU1 μH β| ≤ 1`. -/
theorem abs_singlePlaqU1_le_one (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    |singlePlaqU1 μH β| ≤ 1 := by
  have hZpos : 0 < singlePlaqZ μH β := singlePlaqZ_pos μH β
  have hnum : |singlePlaqHalfTrNum μH β| ≤ singlePlaqZ μH β := by
    unfold singlePlaqHalfTrNum singlePlaqZ
    calc
      |∫ u, SU2.halfTr u * Real.exp (β * SU2.halfTr u) ∂μH|
        ≤ ∫ u, |SU2.halfTr u * Real.exp (β * SU2.halfTr u)| ∂μH := abs_integral_le_integral_abs
      _ ≤ ∫ u, Real.exp (β * SU2.halfTr u) ∂μH := by
          refine integral_mono (integrable_halfTr_mul_exp μH β).abs
            (integrable_exp_halfTr μH β) fun u => ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc
            |SU2.halfTr u| * Real.exp (β * SU2.halfTr u)
              ≤ 1 * Real.exp (β * SU2.halfTr u) :=
                mul_le_mul_of_nonneg_right (SU2.abs_halfTr_le_one u) (Real.exp_pos _).le
            _ = Real.exp (β * SU2.halfTr u) := one_mul _
  unfold singlePlaqU1
  rw [abs_div, abs_of_pos hZpos, div_le_one hZpos]
  exact hnum

/-- Product-integral factorization on `Fin A → SU2`:
    `∫ U, (∏ i : Fin A, f (U i)) ∂(Measure.pi (fun _ => μH)) = (∫ u, f u ∂μH) ^ A`. -/
lemma integral_fin_prod_eq_pow (μH : Measure SU2) [IsProbabilityMeasure μH]
    {f : SU2 → ℝ} (hf : Measurable f) :
    ∀ A : ℕ,
      ∫ U : Fin A → SU2, (∏ i : Fin A, f (U i)) ∂(Measure.pi (fun _ : Fin A => μH)) =
        (∫ u, f u ∂μH) ^ A
  | 0 => by simp
  | A + 1 => by
    have hsplit := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (A + 1) => μH) (0 : Fin (A + 1))
    have hmp : Measure.map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (A + 1) => SU2) (0 : Fin (A + 1))).symm
        (μH.prod (Measure.pi (fun _ : Fin A => μH))) =
        Measure.pi (fun _ : Fin (A + 1) => μH) :=
      hsplit.symm.map_eq
    have hmeas_prod : Measurable (fun U : Fin (A + 1) → SU2 => ∏ i : Fin (A + 1), f (U i)) :=
      Finset.measurable_prod Finset.univ fun i _ => hf.comp (measurable_pi_apply i)
    rw [← hmp, integral_map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (A + 1) => SU2) (0 : Fin (A + 1))).symm.measurable.aemeasurable
      hmeas_prod.aestronglyMeasurable]
    have hpt : ∀ p : SU2 × (Fin A → SU2),
        (∏ i : Fin (A + 1),
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (A + 1) => SU2) (0 : Fin (A + 1))).symm p i)) =
        f p.1 * ∏ j : Fin A, f (p.2 j) := fun p => by
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hpt]
    rw [MeasureTheory.integral_prod_mul (f := f) (g := fun v : Fin A → SU2 => ∏ j : Fin A, f (v j)),
      integral_fin_prod_eq_pow μH hf A, pow_succ']

/-- **Exact Partition Function Factorization for `A` Independent Plaquettes:**
    `indepPlaqZ A μH β = (singlePlaqZ μH β) ^ A`. -/
theorem indepPlaqZ_eq_pow (A : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH] (β : ℝ) :
    indepPlaqZ A μH β = (singlePlaqZ μH β) ^ A := by
  unfold indepPlaqZ prodHaar
  simp_rw [indepPlaqWeight_eq_prod]
  have hf : Measurable (fun u : SU2 => Real.exp (β * SU2.halfTr u)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_halfTr)
  exact integral_fin_prod_eq_pow μH hf A

/-- **Exact Area-Law Wilson-Loop Expectation for `A` Independent Plaquettes:**
    `indepPlaqExpect A μH β (fun U => ∏ i : Fin A, SU2.halfTr (U i)) = (singlePlaqU1 μH β) ^ A`. -/
theorem indepPlaqExpect_prod_halfTr_eq_pow (A : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] (β : ℝ) :
    indepPlaqExpect A μH β (fun U => ∏ i : Fin A, SU2.halfTr (U i)) =
      (singlePlaqU1 μH β) ^ A := by
  unfold indepPlaqExpect
  rw [indepPlaqZ_eq_pow A μH β]
  have hprod :
      (fun U : Fin A → SU2 => (∏ i : Fin A, SU2.halfTr (U i)) * indepPlaqWeight A β U) =
        fun U => ∏ i : Fin A, (SU2.halfTr (U i) * Real.exp (β * SU2.halfTr (U i))) := by
    funext U
    rw [indepPlaqWeight_eq_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  unfold prodHaar
  have hf : Measurable (fun u : SU2 => SU2.halfTr u * Real.exp (β * SU2.halfTr u)) :=
    SU2.measurable_halfTr.mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_halfTr))
  rw [integral_fin_prod_eq_pow μH hf A]
  change ((singlePlaqZ μH β) ^ A)⁻¹ * (singlePlaqHalfTrNum μH β) ^ A =
    (singlePlaqHalfTrNum μH β / singlePlaqZ μH β) ^ A
  rw [div_eq_mul_inv, mul_pow, mul_comm, inv_pow]

/-- **Exact Area-Law Magnitude Decay:**
    `|E[∏_{i=1}^A halfTr(U_i)]| = |u₁(β)|^A`. -/
theorem abs_indepPlaqExpect_prod_halfTr_eq_pow (A : ℕ) (μH : Measure SU2)
    [IsProbabilityMeasure μH] (β : ℝ) :
    |indepPlaqExpect A μH β (fun U => ∏ i : Fin A, SU2.halfTr (U i))| =
      |singlePlaqU1 μH β| ^ A := by
  rw [indepPlaqExpect_prod_halfTr_eq_pow, abs_pow]

-- ============================================================================
-- Section 3B: Exact Reduction of `A` Link-Disjoint 4-Link Plaquettes on `wilsonZ`
-- ============================================================================

/-- Source vertex map for `A` link-disjoint 4-link plaquettes on `V = L = Fin A × Fin 4`. -/
def disjointSrc (A : ℕ) (l : Fin A × Fin 4) : Fin A × Fin 4 := l

/-- Destination vertex map cycling each plaquette's 4 vertices `(i, k) ↦ (i, k + 1)`. -/
def disjointDst (A : ℕ) (l : Fin A × Fin 4) : Fin A × Fin 4 := (l.1, l.2 + 1)

/-- The `i`-th closed 4-link plaquette on `Fin A × Fin 4` traversing `(i,0)→(i,1)→(i,2)→(i,3)→(i,0)`. -/
def disjointPlaq (A : ℕ) (i : Fin A) : Plaq (disjointSrc A) (disjointDst A) where
  e1 := ⟨(i, 0), true⟩
  e2 := ⟨(i, 1), true⟩
  e3 := ⟨(i, 2), true⟩
  e4 := ⟨(i, 3), true⟩
  h12 := rfl
  h23 := rfl
  h34 := rfl
  h41 := rfl

lemma disjointPlaq_injective (A : ℕ) : Function.Injective (disjointPlaq A) := by
  intro i j h
  have he := congrArg (fun p => p.e1.link.1) h
  exact he

/-- Finset of all `A` link-disjoint 4-link plaquettes on `Fin A × Fin 4`. -/
def disjointPlaqs (A : ℕ) : Finset (Plaq (disjointSrc A) (disjointDst A)) :=
  Finset.univ.map ⟨disjointPlaq A, disjointPlaq_injective A⟩

/-- Pushforward of `∏_{k : Fin 4} μH` under 4-link product `u₀ u₁ u₂ u₃` is `μH` by right-invariance. -/
lemma map_fourLinkProduct_eq (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH) :
    Measure.map (fun u : Fin 4 → SU2 =>
      SU2.mul (u 0) (SU2.mul (u 1) (SU2.mul (u 2) (u 3))))
      (Measure.pi (fun _ : Fin 4 => μH)) = μH := by
  let Φ : (Fin 4 → SU2) → SU2 := fun u => SU2.mul (u 0) (SU2.mul (u 1) (SU2.mul (u 2) (u 3)))
  have hΦ_meas : Measurable Φ := by
    have h0 : Measurable (fun u : Fin 4 → SU2 => u 0) := measurable_pi_apply (0 : Fin 4)
    have h1 : Measurable (fun u : Fin 4 → SU2 => u 1) := measurable_pi_apply (1 : Fin 4)
    have h2 : Measurable (fun u : Fin 4 → SU2 => u 2) := measurable_pi_apply (2 : Fin 4)
    have h3 : Measurable (fun u : Fin 4 → SU2 => u 3) := measurable_pi_apply (3 : Fin 4)
    exact SU2.measurable_mul.comp (h0.prodMk
      (SU2.measurable_mul.comp (h1.prodMk (SU2.measurable_mul.comp (h2.prodMk h3)))))
  ext s hs
  rw [Measure.map_apply hΦ_meas hs]
  have hsplit := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin 4 => μH) (0 : Fin 4)
  have heq : Measure.pi (fun _ : Fin 4 => μH) (Φ ⁻¹' s) =
      ∫⁻ u, (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) u ∂(Measure.pi (fun _ : Fin 4 => μH)) := by
    rw [lintegral_indicator (hΦ_meas hs), lintegral_one, Measure.restrict_apply_univ]
  rw [heq]
  have hmp : Measure.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SU2) (0 : Fin 4)).symm
      (μH.prod (Measure.pi (fun _ : Fin 3 => μH))) = Measure.pi (fun _ : Fin 4 => μH) :=
    hsplit.symm.map_eq
  rw [← hmp, lintegral_map (measurable_const.indicator (hΦ_meas hs))
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SU2) (0 : Fin 4)).symm.measurable]
  rw [lintegral_prod_symm]
  · have hinner : ∀ v : Fin 3 → SU2,
        ∫⁻ u0, (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞))
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SU2) (0 : Fin 4)).symm (u0, v)) ∂μH =
        μH s := by
      intro v
      let w : SU2 := SU2.mul (v 0) (SU2.mul (v 1) (v 2))
      have hpt : ∀ u0 : SU2,
          (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞))
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SU2) (0 : Fin 4)).symm (u0, v)) =
          s.indicator (fun _ => (1 : ℝ≥0∞)) (SU2.mul u0 w) := by
        intro u0
        have hval : Φ ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SU2) (0 : Fin 4)).symm (u0, v)) =
            SU2.mul u0 w := by
          simp [Φ, w, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rfl
        by_cases hmem : SU2.mul u0 w ∈ s
        · rw [Set.indicator_of_mem (by rwa [Set.mem_preimage, hval]), Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem (by rwa [Set.mem_preimage, hval]), Set.indicator_of_notMem hmem]
      simp_rw [hpt]
      rw [← lintegral_map (measurable_const.indicator hs) (measurable_mul_right w), hRight w,
        lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ]
    simp_rw [hinner]
    rw [lintegral_const, measure_univ, mul_one]
  · exact ((measurable_const.indicator (hΦ_meas hs)).comp
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => SU2) (0 : Fin 4)).symm.measurable).aemeasurable

/-- The joint distribution of the `A` link-disjoint 4-link plaquette holonomies under
    `prodHaar (Fin A × Fin 4) μH` is identically `prodHaar (Fin A) μH`. -/
theorem map_disjointPlaqHolonomies_eq (A : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH) :
    Measure.map (fun U : Fin A × Fin 4 → SU2 => fun i : Fin A => plaqHolonomy U (disjointPlaq A i))
      (prodHaar (Fin A × Fin 4) μH) = prodHaar (Fin A) μH := by
  let Φ : (Fin 4 → SU2) → SU2 := fun u => SU2.mul (u 0) (SU2.mul (u 1) (SU2.mul (u 2) (u 3)))
  have hΦ_meas : Measurable Φ := by
    have h0 : Measurable (fun u : Fin 4 → SU2 => u 0) := measurable_pi_apply (0 : Fin 4)
    have h1 : Measurable (fun u : Fin 4 → SU2 => u 1) := measurable_pi_apply (1 : Fin 4)
    have h2 : Measurable (fun u : Fin 4 → SU2 => u 2) := measurable_pi_apply (2 : Fin 4)
    have h3 : Measurable (fun u : Fin 4 → SU2 => u 3) := measurable_pi_apply (3 : Fin 4)
    exact SU2.measurable_mul.comp (h0.prodMk
      (SU2.measurable_mul.comp (h1.prodMk (SU2.measurable_mul.comp (h2.prodMk h3)))))
  let eCurry : (Fin A × Fin 4 → SU2) ≃ᵐ (Fin A → Fin 4 → SU2) :=
    MeasurableEquiv.curry (Fin A) (Fin 4) SU2
  have hcurry_symm : Measure.map eCurry.symm
      (Measure.pi (fun _ : Fin A => Measure.pi (fun _ : Fin 4 => μH))) =
      Measure.pi (fun _ : Fin A × Fin 4 => μH) := by
    symm
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply eCurry.symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : eCurry.symm ⁻¹' Set.univ.pi t =
        Set.univ.pi (fun i : Fin A => Set.univ.pi (fun k : Fin 4 => t (i, k))) := by
      ext f
      simp [eCurry, Prod.forall]
    rw [hpre, Measure.pi_pi]
    have hinner : ∀ i : Fin A,
        Measure.pi (fun _ : Fin 4 => μH) (Set.univ.pi fun k : Fin 4 => t (i, k)) =
          ∏ k : Fin 4, μH (t (i, k)) := fun i => by
      rw [Measure.pi_pi]
    simp_rw [hinner]
    exact (Fintype.prod_prod_type (fun p : Fin A × Fin 4 => μH (t p))).symm
  have hcurry_mp : Measure.map eCurry (Measure.pi (fun _ : Fin A × Fin 4 => μH)) =
      Measure.pi (fun _ : Fin A => Measure.pi (fun _ : Fin 4 => μH)) := by
    rw [← hcurry_symm, Measure.map_map eCurry.measurable eCurry.symm.measurable]
    have hcomp : (eCurry ∘ eCurry.symm) = id := funext eCurry.apply_symm_apply
    rw [hcomp, Measure.map_id]
  let Ψ : (Fin A → Fin 4 → SU2) → (Fin A → SU2) := fun f i => Φ (f i)
  have hΨ_meas : Measurable Ψ :=
    measurable_pi_lambda _ fun i => hΦ_meas.comp (measurable_pi_apply i)
  have hcomp :
      (fun U : Fin A × Fin 4 → SU2 => fun i : Fin A => plaqHolonomy U (disjointPlaq A i)) =
        Ψ ∘ eCurry := by
    funext U i
    simp [plaqHolonomy, disjointPlaq, OrientedLink.eval, Φ, Ψ, eCurry]
  unfold prodHaar
  rw [hcomp, ← Measure.map_map hΨ_meas eCurry.measurable, hcurry_mp]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin A => Measure.pi (fun _ : Fin 4 => μH))
    (f := fun _ : Fin A => Φ) (fun _ => hΦ_meas.aemeasurable)
  change Measure.map (fun (f : Fin A → Fin 4 → SU2) (i : Fin A) => Φ (f i)) _ = _
  rw [hpi]
  congr 1
  funext i
  exact map_fourLinkProduct_eq μH hRight

/-- **Exact Partition Function Factorization on Genuine 4-Link Disjoint Plaquettes (`wilsonZ`):**
    `wilsonZ (prodHaar (Fin A × Fin 4) μH) β (disjointPlaqs A) = (singlePlaqZ μH β) ^ A`. -/
theorem wilsonZ_disjointPlaqs_eq_pow (A : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH) (β : ℝ) :
    wilsonZ (prodHaar (Fin A × Fin 4) μH) β (disjointPlaqs A) =
      (singlePlaqZ μH β) ^ A := by
  let H : (Fin A × Fin 4 → SU2) → (Fin A → SU2) :=
    fun U i => plaqHolonomy U (disjointPlaq A i)
  have hH_meas : Measurable H :=
    measurable_pi_lambda _ fun i => measurable_plaqHolonomy (disjointPlaq A i)
  have hact : ∀ U, wilsonAction (disjointPlaqs A) U = indepPlaqAction A (H U) := fun U => by
    unfold wilsonAction disjointPlaqs indepPlaqAction
    rw [Finset.sum_map]
    rfl
  have hw : ∀ U, wilsonWeight β (disjointPlaqs A) U = indepPlaqWeight A β (H U) := fun U => by
    unfold wilsonWeight indepPlaqWeight
    rw [hact U]
  unfold wilsonZ
  simp_rw [hw]
  have hindep_meas : Measurable (indepPlaqWeight A β) := by
    unfold indepPlaqWeight indepPlaqAction
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
        SU2.measurable_halfTr.comp (measurable_pi_apply i)))
  rw [← integral_map hH_meas.aemeasurable hindep_meas.aestronglyMeasurable,
    map_disjointPlaqHolonomies_eq A μH hRight]
  exact indepPlaqZ_eq_pow A μH β

/-- **Exact Area-Law Expectation on Genuine 4-Link Disjoint Plaquettes (`wilsonExpect`):**
    `wilsonExpect (prodHaar (Fin A × Fin 4) μH) β (disjointPlaqs A) (∏_i halfTr(U_{p_i})) = (singlePlaqU1 μH β) ^ A`. -/
theorem wilsonExpect_disjointPlaqs_prod_eq_pow (A : ℕ) (μH : Measure SU2) [IsProbabilityMeasure μH]
    (hRight : ∀ h : SU2, Measure.map (fun u => SU2.mul u h) μH = μH) (β : ℝ) :
    wilsonExpect (prodHaar (Fin A × Fin 4) μH) β (disjointPlaqs A)
      (fun U => ∏ i : Fin A, SU2.halfTr (plaqHolonomy U (disjointPlaq A i))) =
      (singlePlaqU1 μH β) ^ A := by
  let H : (Fin A × Fin 4 → SU2) → (Fin A → SU2) :=
    fun U i => plaqHolonomy U (disjointPlaq A i)
  have hH_meas : Measurable H :=
    measurable_pi_lambda _ fun i => measurable_plaqHolonomy (disjointPlaq A i)
  have hw : ∀ U, wilsonWeight β (disjointPlaqs A) U = indepPlaqWeight A β (H U) := fun U => by
    unfold wilsonWeight indepPlaqWeight wilsonAction disjointPlaqs indepPlaqAction
    rw [Finset.sum_map]
    rfl
  unfold wilsonExpect
  rw [wilsonZ_disjointPlaqs_eq_pow A μH hRight β]
  have hfun :
      (fun U => (∏ i : Fin A, SU2.halfTr (plaqHolonomy U (disjointPlaq A i))) *
          wilsonWeight β (disjointPlaqs A) U) =
        fun U => (fun V : Fin A → SU2 =>
          (∏ i : Fin A, SU2.halfTr (V i)) * indepPlaqWeight A β V) (H U) := by
    funext U
    rw [hw U]
  rw [hfun]
  have hprod_meas : Measurable (fun V : Fin A → SU2 =>
      (∏ i : Fin A, SU2.halfTr (V i)) * indepPlaqWeight A β V) := by
    have h1 : Measurable (fun V : Fin A → SU2 => ∏ i : Fin A, SU2.halfTr (V i)) :=
      Finset.measurable_prod Finset.univ fun i _ => SU2.measurable_halfTr.comp (measurable_pi_apply i)
    have h2 : Measurable (indepPlaqWeight A β) := by
      unfold indepPlaqWeight indepPlaqAction
      exact Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
          SU2.measurable_halfTr.comp (measurable_pi_apply i)))
    exact h1.mul h2
  rw [← integral_map hH_meas.aemeasurable hprod_meas.aestronglyMeasurable,
    map_disjointPlaqHolonomies_eq A μH hRight]
  have hZ := indepPlaqZ_eq_pow A μH β
  rw [← hZ]
  exact indepPlaqExpect_prod_halfTr_eq_pow A μH β

-- ============================================================================
-- Section 3C: Exact Evaluation on Continuous `SU(2)` Haar (`s3Moment`) & Strict Decay
-- ============================================================================

/-- Exact evaluation of `singlePlaqZ su2HaarOnSU2 β` via the `S³` Bessel moment `s3Moment β 0`. -/
theorem singlePlaqZ_su2HaarOnSU2 (β : ℝ) :
    singlePlaqZ su2HaarOnSU2 β = (2 / Real.pi) * s3Moment β 0 := by
  unfold singlePlaqZ s3Moment s3Weight
  have hf : Continuous (fun x : ℝ => Real.exp (β * x)) := by fun_prop
  rw [su2HaarOnSU2_integral_halfTr_eq_semicircle hf]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp

/-- Exact evaluation of `singlePlaqHalfTrNum su2HaarOnSU2 β` via `s3Moment β 1`. -/
theorem singlePlaqHalfTrNum_su2HaarOnSU2 (β : ℝ) :
    singlePlaqHalfTrNum su2HaarOnSU2 β = (2 / Real.pi) * s3Moment β 1 := by
  unfold singlePlaqHalfTrNum s3Moment s3Weight
  have hf : Continuous (fun x : ℝ => x * Real.exp (β * x)) := by fun_prop
  rw [su2HaarOnSU2_integral_halfTr_eq_semicircle hf]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  ring

/-- Exact evaluation of `singlePlaqU1 su2HaarOnSU2 β` as the physical `SU(2)` character ratio
    `u₁(β) = s3Moment β 1 / s3Moment β 0 = I₂(β) / I₁(β)`. -/
theorem singlePlaqU1_su2HaarOnSU2 (β : ℝ) :
    singlePlaqU1 su2HaarOnSU2 β = s3Moment β 1 / s3Moment β 0 := by
  unfold singlePlaqU1
  rw [singlePlaqHalfTrNum_su2HaarOnSU2, singlePlaqZ_su2HaarOnSU2]
  have h2pi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ h2pi]

/-- **Strict Exponential Area-Law Rate on Actual Continuous `SU(2)` Haar:**
    For EVERY finite coupling `β : ℝ`, `|singlePlaqU1 su2HaarOnSU2 β| < 1` strictly. -/
theorem abs_singlePlaqU1_su2HaarOnSU2_lt_one (β : ℝ) :
    |singlePlaqU1 su2HaarOnSU2 β| < 1 := by
  rw [singlePlaqU1_su2HaarOnSU2]
  have hZpos : 0 < s3Moment β 0 := s3Moment_zero_pos β
  rw [abs_div, abs_of_pos hZpos, div_lt_one hZpos, abs_lt]
  constructor
  · have hpos : 0 < ∫ x in (-1 : ℝ)..1, (1 + x) * s3Weight β x := by
      refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
        ((continuous_const.add continuous_id).mul (s3Weight_continuous β)).continuousOn
        (fun x hx => mul_nonneg (by linarith [hx.1]) (s3Weight_nonneg β x))
        ⟨0, ⟨by norm_num, by norm_num⟩,
          mul_pos (by norm_num) (s3Weight_pos β 0 ⟨by norm_num, by norm_num⟩)⟩
    have hsplit : ∫ x in (-1 : ℝ)..1, (1 + x) * s3Weight β x =
        s3Moment β 0 + s3Moment β 1 := by
      unfold s3Moment
      have hpt : ∀ x : ℝ, (1 + x) * s3Weight β x =
          x ^ 0 * s3Weight β x + x ^ 1 * s3Weight β x := fun x => by ring
      simp_rw [hpt]
      exact intervalIntegral.integral_add
        (s3Moment_integrable β 0 (-1) 1) (s3Moment_integrable β 1 (-1) 1)
    linarith
  · have hpos : 0 < ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight β x := by
      refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
        ((continuous_const.sub continuous_id).mul (s3Weight_continuous β)).continuousOn
        (fun x hx => mul_nonneg (by linarith [hx.2]) (s3Weight_nonneg β x))
        ⟨0, ⟨by norm_num, by norm_num⟩,
          mul_pos (by norm_num) (s3Weight_pos β 0 ⟨by norm_num, by norm_num⟩)⟩
    have hsplit : ∫ x in (-1 : ℝ)..1, (1 - x) * s3Weight β x =
        s3Moment β 0 - s3Moment β 1 := by
      unfold s3Moment
      have hpt : ∀ x : ℝ, (1 - x) * s3Weight β x =
          x ^ 0 * s3Weight β x - x ^ 1 * s3Weight β x := fun x => by ring
      simp_rw [hpt]
      exact intervalIntegral.integral_sub
        (s3Moment_integrable β 0 (-1) 1) (s3Moment_integrable β 1 (-1) 1)
    linarith

/-- **Headline Area-Law Expectation on Actual Continuous `SU(2)` Product-Haar Wilson Measure:**
    For `A` link-disjoint 4-link plaquettes on `prodHaar (Fin A × Fin 4) su2HaarOnSU2`,
    `|⟨∏_{i=1}^A (1/2) Re Tr(U_{p_i})⟩| = |s3Moment β 1 / s3Moment β 0| ^ A` with
    `|s3Moment β 1 / s3Moment β 0| < 1`. -/
theorem wilsonExpect_disjointPlaqs_su2Haar_area_law (A : ℕ) (β : ℝ) :
    |wilsonExpect (prodHaar (Fin A × Fin 4) su2HaarOnSU2) β (disjointPlaqs A)
      (fun U => ∏ i : Fin A, SU2.halfTr (plaqHolonomy U (disjointPlaq A i)))| =
      |s3Moment β 1 / s3Moment β 0| ^ A ∧ |s3Moment β 1 / s3Moment β 0| < 1 := by
  refine ⟨?_, ?_⟩
  · rw [wilsonExpect_disjointPlaqs_prod_eq_pow A su2HaarOnSU2 su2HaarOnSU2_mul_right_invariant β,
      singlePlaqU1_su2HaarOnSU2, abs_pow]
  · simpa [singlePlaqU1_su2HaarOnSU2] using abs_singlePlaqU1_su2HaarOnSU2_lt_one β

end IndependentPlaquetteAreaLaw

end MathIR.YM.SU2ProductHaarWilsonAreaLaw

#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2_mul_left_invariant
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.su2HaarOnSU2_mul_right_invariant
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.map_halfTr_su2HaarOnSU2
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.prodHaar_gauge_invariant
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.wilsonMeasure_gauge_invariant
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.wilsonExpect_gauge_invariant
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.wilsonMeasure_su2Haar_gauge_invariant
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.elitzur_single_link_vanishes
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.elitzur_open_path_vanishes
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.elitzur_single_link_vanishes_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.elitzur_open_path_vanishes_su2Haar
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.indepPlaqZ_eq_pow
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.indepPlaqExpect_prod_halfTr_eq_pow
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.abs_indepPlaqExpect_prod_halfTr_eq_pow
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.wilsonZ_disjointPlaqs_eq_pow
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.wilsonExpect_disjointPlaqs_prod_eq_pow
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.abs_singlePlaqU1_su2HaarOnSU2_lt_one
#print axioms MathIR.YM.SU2ProductHaarWilsonAreaLaw.wilsonExpect_disjointPlaqs_su2Haar_area_law

