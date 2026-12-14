import Mathlib.Tactic.NoncommRing
import MathIR.YM.SU2BlockedChessboardDyadicLinkBridge

/-!
# Local finite-energy bound for the stationary two-slice Wilson density

A change confined to a spatial link set in both slices has a density ratio
controlled by the incident spatial plaquettes and the changed kinetic terms.
The principal eigenfunction's local ratio follows from the same positive Wilson
kernel, so the bound retains no total-volume factor. This exploratory result
does not establish the concentration of a particular event or an infrared gap.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2BlockedChessboardDyadicLink
open MathIR.YM.SU2SlabConfined4DBlocking

namespace MathIR.YM.SU2SlabLocalDensityRatio

noncomputable section

variable {S : SpatialSlice} {β : ℝ}

/-- The spatial plaquettes whose holonomies may change when a link in `A` changes. -/
def incidentPlaquettes (S : SpatialSlice) (A : Finset S.Edge) : Finset S.Plaq := by
  classical
  exact Finset.univ.filter fun p => S.p0 p ∈ A ∨ S.p1 p ∈ A ∨ S.p2 p ∈ A ∨ S.p3 p ∈ A

private def agreesOutside (A : Finset S.Edge) (U V : SpatialConfig S) : Prop :=
  ∀ e, e ∉ A → U e = V e

private lemma sum_diff_le_card_mul {ι : Type*} [Fintype ι]
    (A : Finset ι) (f g : ι → ℝ) (bound : ℝ)
    (hfg : ∀ i, i ∉ A → f i = g i)
    (hbound : ∀ i, i ∈ A → f i - g i ≤ bound) :
    (∑ i, f i) - (∑ i, g i) ≤ bound * (A.card : ℝ) := by
  classical
  rw [← Finset.sum_sub_distrib]
  have hsum : ∑ i ∈ A, (f i - g i) = ∑ i, (f i - g i) :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi => sub_eq_zero.mpr (hfg i hi)
  rw [← hsum]
  calc
    _ ≤ ∑ _i ∈ A, bound := Finset.sum_le_sum hbound
    _ = _ := by simp [mul_comm]

private lemma plaquette_agreesOutside {A : Finset S.Edge} {U V : SpatialConfig S}
    (hUV : agreesOutside A U V) (p : S.Plaq) (hp : p ∉ incidentPlaquettes S A) :
    plaqHolonomy S U p = plaqHolonomy S V p := by
  classical
  simp only [incidentPlaquettes, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
  simp only [plaqHolonomy, hUV _ hp.1, hUV _ hp.2.1, hUV _ hp.2.2.1, hUV _ hp.2.2.2]

private lemma spatial_diff_le_of_defects {A : Finset S.Edge} {U V : SpatialConfig S}
    (hUV : agreesOutside A U V) {ε : ℝ}
    (hε : ∀ p ∈ incidentPlaquettes S A, 1 - halfReTr (plaqHolonomy S V p) ≤ ε) :
    spatialWilsonAction S U - spatialWilsonAction S V ≤ ε * ((incidentPlaquettes S A).card : ℝ) := by
  unfold spatialWilsonAction
  apply sum_diff_le_card_mul
  · intro p hp
    rw [plaquette_agreesOutside hUV p hp]
  · intro p hp
    linarith [(halfReTr_mem_Icc (plaqHolonomy S U p)).2, hε p hp]

private lemma kinetic_diff_le_of_defects {A : Finset S.Edge} {U U' V V' : SpatialConfig S}
    (hU : agreesOutside A U U') (hV : agreesOutside A V V') {ε : ℝ}
    (hε : ∀ e ∈ A, 1 - halfReTr (U' e * (V' e)⁻¹) ≤ ε) :
    interSliceKinetic S U V - interSliceKinetic S U' V' ≤ ε * (A.card : ℝ) := by
  unfold interSliceKinetic
  apply sum_diff_le_card_mul
  · exact fun e he => by rw [hU e he, hV e he]
  · intro e he
    linarith [(halfReTr_mem_Icc (U e * (V e)⁻¹)).2, hε e he]

private lemma spatial_diff_le {A : Finset S.Edge} {U V : SpatialConfig S}
    (hUV : agreesOutside A U V) :
    spatialWilsonAction S U - spatialWilsonAction S V ≤ 2 * ((incidentPlaquettes S A).card : ℝ) :=
  spatial_diff_le_of_defects hUV fun p _ => by linarith [(halfReTr_mem_Icc (plaqHolonomy S V p)).1]

private lemma kinetic_diff_le {A : Finset S.Edge} {U U' V V' : SpatialConfig S}
    (hU : agreesOutside A U U') (hV : agreesOutside A V V') :
    interSliceKinetic S U V - interSliceKinetic S U' V' ≤ 2 * (A.card : ℝ) :=
  kinetic_diff_le_of_defects hU hV fun e _ => by linarith [(halfReTr_mem_Icc (U' e * (V' e)⁻¹)).1]

private lemma kernel_le_of_diffs (hβ : 0 ≤ β) (U U' V V' : SpatialConfig S) {p q b : ℝ}
    (hU : spatialWilsonAction S U - spatialWilsonAction S U' ≤ 2 * p)
    (hV : spatialWilsonAction S V - spatialWilsonAction S V' ≤ 2 * q)
    (hK : interSliceKinetic S U V - interSliceKinetic S U' V' ≤ 2 * b) :
    wilsonTransferKernel S β U V ≤ Real.exp (β * (p + q + 2 * b)) *
      wilsonTransferKernel S β U' V' := by
  simp only [wilsonTransferKernel, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hU (show 0 ≤ β / 2 by positivity),
    mul_le_mul_of_nonneg_left hV (show 0 ≤ β / 2 by positivity), mul_le_mul_of_nonneg_left hK hβ]

/-- With both outer slices pinned, the three Wilson kernels are the
conditional density up to normalization. A small replacement defect on
each affected term controls the density loss by the sum of those defects. -/
theorem pinned_pair_kernel_le_of_defects (hβ : 0 ≤ β) (A : Finset S.Edge)
    (W U U' V V' Z : SpatialConfig S) (ε : ℝ)
    (hU : ∀ e, e ∉ A → U e = U' e) (hV : ∀ e, e ∉ A → V e = V' e)
    (hPU : ∀ p ∈ incidentPlaquettes S A, 1 - halfReTr (plaqHolonomy S U' p) ≤ ε)
    (hPV : ∀ p ∈ incidentPlaquettes S A, 1 - halfReTr (plaqHolonomy S V' p) ≤ ε)
    (hWU : ∀ e ∈ A, 1 - halfReTr (W e * (U' e)⁻¹) ≤ ε)
    (hUV : ∀ e ∈ A, 1 - halfReTr (U' e * (V' e)⁻¹) ≤ ε)
    (hVZ : ∀ e ∈ A, 1 - halfReTr (V' e * (Z e)⁻¹) ≤ ε) :
    wilsonTransferKernel S β W U * wilsonTransferKernel S β U V * wilsonTransferKernel S β V Z ≤
      Real.exp (β * ε * (2 * ((incidentPlaquettes S A).card : ℝ) + 3 * (A.card : ℝ))) *
        (wilsonTransferKernel S β W U' * wilsonTransferKernel S β U' V' *
          wilsonTransferKernel S β V' Z) := by
  have h₁ := spatial_diff_le_of_defects hU hPU
  have h₂ := spatial_diff_le_of_defects hV hPV
  have h₃ := kinetic_diff_le_of_defects (fun _ _ => rfl) hU hWU
  have h₄ := kinetic_diff_le_of_defects hU hV hUV
  have h₅ := kinetic_diff_le_of_defects hV (fun _ _ => rfl) hVZ
  simp only [wilsonTransferKernel, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left h₁ hβ, mul_le_mul_of_nonneg_left h₂ hβ,
    mul_le_mul_of_nonneg_left h₃ hβ, mul_le_mul_of_nonneg_left h₄ hβ,
    mul_le_mul_of_nonneg_left h₅ hβ]

private lemma vacuum_le_of_kernel_ratio (E : PrincipalEigenpair S β)
    {U U' : SpatialConfig S} (c : ℝ)
    (hK : ∀ V, wilsonTransferKernel S β U V ≤ c * wilsonTransferKernel S β U' V) :
    E.ψ0 U ≤ c * E.ψ0 U' := by
  have iK (X : SpatialConfig S) :=
    kernelOp_integrable_right (sliceHaar S) (wilsonTransferKernelBM S β) E.ψ0 X
  have hmono : transferOp S β E.ψ0 U ≤ c * transferOp S β E.ψ0 U' := by
    rw [transferOp_apply, transferOp_apply, ← integral_const_mul]
    apply integral_mono (iK U) ((iK U').const_mul c)
    intro V
    change wilsonTransferKernel S β U V * E.ψ0 V ≤
      c * (wilsonTransferKernel S β U' V * E.ψ0 V)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hK V) (E.ψ0_pos V).le
  rw [E.eigen] at hmono
  change E.r0 * E.ψ0 U ≤ c * (E.r0 * E.ψ0 U') at hmono
  exact le_of_mul_le_mul_left (by simpa [mul_left_comm] using hmono) E.r0_pos

private lemma vacuum_le {A : Finset S.Edge} (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    {U U' : SpatialConfig S} (hU : agreesOutside A U U') :
    E.ψ0 U ≤ Real.exp (β * ((incidentPlaquettes S A).card + 2 * A.card)) * E.ψ0 U' := by
  apply vacuum_le_of_kernel_ratio E
  intro V
  simpa using kernel_le_of_diffs hβ U U' V V (spatial_diff_le hU) (q := 0)
    (by simp) (kinetic_diff_le hU (fun _ _ => rfl))

/-- Density of the stationary Wilson vacuum times its one-step Doob kernel,
written relative to two Haar slices. -/
def twoSliceDensity (E : PrincipalEigenpair S β) (U V : SpatialConfig S) : ℝ :=
  E.ψ0 U * wilsonTransferKernel S β U V * E.ψ0 V / E.r0

private lemma twoSliceDensity_le_of_factor_ratios (E : PrincipalEigenpair S β)
    (U U' V V' : SpatialConfig S) (a b c : ℝ)
    (hU : E.ψ0 U ≤ Real.exp a * E.ψ0 U')
    (hV : E.ψ0 V ≤ Real.exp c * E.ψ0 V')
    (hK : wilsonTransferKernel S β U V ≤ Real.exp b * wilsonTransferKernel S β U' V') :
    twoSliceDensity E U V ≤ Real.exp (a + b + c) * twoSliceDensity E U' V' := by
  have hcu := mul_nonneg (Real.exp_pos a).le (E.ψ0_pos U').le
  have hcK := mul_nonneg (Real.exp_pos b).le (wilsonTransferKernel_pos S β U' V').le
  have h := mul_le_mul (mul_le_mul hU hK (wilsonTransferKernel_pos S β U V).le hcu)
    hV (E.ψ0_pos V).le (mul_nonneg hcu hcK)
  unfold twoSliceDensity
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ E.r0_pos.le
  refine h.trans_eq ?_
  rw [Real.exp_add, Real.exp_add]
  ring

/-- Exact local comparison on the stationary Wilson two-slice density.
Every ordered pair of points on a fixed-exterior fibre obeys this bound. -/
theorem twoSliceDensity_le_of_eq_outside (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (A : Finset S.Edge) (U U' V V' : SpatialConfig S)
    (hU : ∀ e, e ∉ A → U e = U' e) (hV : ∀ e, e ∉ A → V e = V' e) :
    twoSliceDensity E U V ≤ Real.exp (β * (4 * (incidentPlaquettes S A).card + 6 * A.card)) *
      twoSliceDensity E U' V' := by
  have h := twoSliceDensity_le_of_factor_ratios E U U' V V' _ _ _
    (vacuum_le hβ E hU) (vacuum_le hβ E hV)
    (kernel_le_of_diffs hβ U U' V V' (spatial_diff_le hU) (spatial_diff_le hV)
      (kinetic_diff_le hU hV))
  rw [show β * (4 * ((incidentPlaquettes S A).card : ℝ) + 6 * A.card) =
    β * ((incidentPlaquettes S A).card + 2 * A.card) +
    β * ((incidentPlaquettes S A).card + (incidentPlaquettes S A).card + 2 * A.card) +
    β * ((incidentPlaquettes S A).card + 2 * A.card) by ring]
  exact h

def chordDistance (U V : SU2Mat) : ℝ := Real.sqrt (s3DistSq U V)

private lemma halfReTr_sub_le_chordDistance (U V : SU2Mat) :
    halfReTr U - halfReTr V ≤ chordDistance U V := by
  have hsq : (halfReTr U - halfReTr V) ^ 2 ≤ s3DistSq U V := by
    rw [halfReTr_eq_coord0, halfReTr_eq_coord0]
    unfold s3DistSq sqNorm4
    change ((su2ToS3 U).1 0 - (su2ToS3 V).1 0) ^ 2 ≤ _
    nlinarith [sq_nonneg ((su2ToS3 U).1 1 - (su2ToS3 V).1 1),
      sq_nonneg ((su2ToS3 U).1 2 - (su2ToS3 V).1 2),
      sq_nonneg ((su2ToS3 U).1 3 - (su2ToS3 V).1 3)]
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hroot
  exact (le_abs_self _).trans hroot

/-- Total link displacement on the spatial slice. -/
def edgeChordSum (U V : SpatialConfig S) : ℝ := ∑ e, chordDistance (U e) (V e)

/-- Total link chord displacement is continuous on pairs of slices. -/
theorem continuous_edgeChordSum :
    Continuous (fun Z : SpatialConfig S × SpatialConfig S => edgeChordSum Z.1 Z.2) := by
  unfold edgeChordSum
  refine continuous_finsetSum _ fun e _ => Real.continuous_sqrt.comp ?_
  unfold s3DistSq sqNorm4
  have h (i : Fin 4) : Continuous (fun Z : SpatialConfig S × SpatialConfig S =>
      ((su2ToS3 (Z.1 e)).1 i - (su2ToS3 (Z.2 e)).1 i) ^ 2) := by
    have hCoord : Continuous (fun U : SU2Mat => (su2ToS3 U).1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp su2ToS3Homeomorph.continuous)
    have hU : Continuous (fun Z : SpatialConfig S × SpatialConfig S => Z.1 e) :=
      (continuous_apply e).comp continuous_fst
    have hV : Continuous (fun Z : SpatialConfig S × SpatialConfig S => Z.2 e) :=
      (continuous_apply e).comp continuous_snd
    exact ((hCoord.comp hU).sub (hCoord.comp hV)).pow 2
  exact (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem edgeChordSum_self (U : SpatialConfig S) : edgeChordSum U U = 0 := by
  simp [edgeChordSum, chordDistance, s3DistSq_self]

/-- A common center gives a triangle bound on the total link displacement. -/
theorem edgeChordSum_le_via (U V W : SpatialConfig S) :
    edgeChordSum U V ≤ edgeChordSum U W + edgeChordSum V W := by
  unfold edgeChordSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => ?_
  unfold chordDistance
  rw [s3DistSq_symm (V e) (W e)]
  exact sqrt_s3DistSq_triangle (U e) (W e) (V e)

/-- Total displacement counted once per occurrence of a link in a plaquette. -/
def plaquetteChordSum (U V : SpatialConfig S) : ℝ :=
  ∑ p, (chordDistance (U (S.p0 p)) (V (S.p0 p)) +
    chordDistance (U (S.p1 p)) (V (S.p1 p)) +
    chordDistance (U (S.p2 p)) (V (S.p2 p)) +
    chordDistance (U (S.p3 p)) (V (S.p3 p)))

/-- A single plaquette trace changes by at most the sum of its four link
chord displacements. -/
theorem plaqTrace_diff_le_linkChords (U V : SpatialConfig S) (p : S.Plaq) :
    halfReTr (plaqHolonomy S U p) - halfReTr (plaqHolonomy S V p) ≤
      chordDistance (U (S.p0 p)) (V (S.p0 p)) +
      chordDistance (U (S.p1 p)) (V (S.p1 p)) +
      chordDistance (U (S.p2 p)) (V (S.p2 p)) +
      chordDistance (U (S.p3 p)) (V (S.p3 p)) := by
  refine (halfReTr_sub_le_chordDistance _ _).trans ?_
  unfold plaqHolonomy chordDistance
  have h₁ := sqrt_s3DistSq_mul_le (U (S.p0 p)) (U (S.p1 p)) (V (S.p0 p)) (V (S.p1 p))
  have h₂ := sqrt_s3DistSq_mul_le (U (S.p0 p) * U (S.p1 p)) (U (S.p2 p))⁻¹
    (V (S.p0 p) * V (S.p1 p)) (V (S.p2 p))⁻¹
  have h₃ := sqrt_s3DistSq_mul_le (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹) (U (S.p3 p))⁻¹
    (V (S.p0 p) * V (S.p1 p) * (V (S.p2 p))⁻¹) (V (S.p3 p))⁻¹
  rw [s3DistSq_inv] at h₂ h₃
  linarith

private lemma spatial_diff_le_chords (U V : SpatialConfig S) :
    spatialWilsonAction S U - spatialWilsonAction S V ≤ plaquetteChordSum U V := by
  unfold spatialWilsonAction plaquetteChordSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun p _ => plaqTrace_diff_le_linkChords U V p

private lemma kinetic_diff_le_chords (U U' V V' : SpatialConfig S) :
    interSliceKinetic S U V - interSliceKinetic S U' V' ≤ edgeChordSum U U' + edgeChordSum V V' := by
  unfold interSliceKinetic edgeChordSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ => (halfReTr_sub_le_chordDistance _ _).trans ?_
  have h := sqrt_s3DistSq_mul_le (U e) (V e)⁻¹ (U' e) (V' e)⁻¹
  rw [s3DistSq_inv] at h
  exact h

/-- Changing the source slice in the unnormalized Doob likelihood only
varies the kinetic exponent after cancellation of source-only factors. -/
theorem kinetic_start_tilt_bounds (hβ : 0 ≤ β) (U U' V : SpatialConfig S) :
    Real.exp (-β * edgeChordSum U U') ≤
        Real.exp (β * (interSliceKinetic S U' V - interSliceKinetic S U V)) ∧
      Real.exp (β * (interSliceKinetic S U' V - interSliceKinetic S U V)) ≤
        Real.exp (β * edgeChordSum U U') := by
  have hv : edgeChordSum V V = 0 := by
    simp [edgeChordSum, chordDistance, s3DistSq_self]
  have hsym : edgeChordSum U' U = edgeChordSum U U' := by
    unfold edgeChordSum
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold chordDistance
    rw [s3DistSq_symm]
  have hlow := kinetic_diff_le_chords U U' V V
  have hhigh := kinetic_diff_le_chords U' U V V
  rw [hv, add_zero] at hlow
  rw [hv, add_zero, hsym] at hhigh
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlow hβ]
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hhigh hβ)

/-- After removing the source spatial half-action, the actual Wilson ground
state varies only by the kinetic tilt. The bound uses the total chord
displacement of the changed links. -/
theorem halfActionNormalizedVacuum_le (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (U V : SpatialConfig S) :
    E.ψ0 U / Real.exp ((β / 2) * spatialWilsonAction S U) ≤
      Real.exp (β * edgeChordSum U V) *
        (E.ψ0 V / Real.exp ((β / 2) * spatialWilsonAction S V)) := by
  let w (X : SpatialConfig S) := Real.exp ((β / 2) * spatialWilsonAction S X)
  let c := Real.exp (β * edgeChordSum U V)
  have hw (X : SpatialConfig S) : 0 < w X := Real.exp_pos _
  have hK (W : SpatialConfig S) :
      wilsonTransferKernel S β U W ≤ (c * w U / w V) * wilsonTransferKernel S β V W := by
    have hTilt := Real.exp_le_exp.mp (kinetic_start_tilt_bounds hβ U V W).1
    have hKin : Real.exp (β * interSliceKinetic S U W) ≤
        c * Real.exp (β * interSliceKinetic S V W) := by
      dsimp [c]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hTilt])
    calc
      wilsonTransferKernel S β U W ≤
          w U * (c * Real.exp (β * interSliceKinetic S V W)) * w W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKin (hw U).le) (hw W).le
      _ = (c * w U / w V) * wilsonTransferKernel S β V W := by
        change _ = (c * w U / w V) * (w V * Real.exp (β * interSliceKinetic S V W) * w W)
        field_simp [(hw V).ne']
  have hψ := vacuum_le_of_kernel_ratio E (c * w U / w V) hK
  change E.ψ0 U / w U ≤ c * (E.ψ0 V / w V)
  apply (div_le_iff₀ (hw U)).mpr
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hψ

/-- Algebra for the relative variance of a bounded Wilson likelihood. Here
the first and second moments are `m` and `s`, and the likelihood is in `[a,b]`. -/
lemma likelihood_relativeVariance_bound (a b m s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmoment : s ≤ (a + b) * m - a * b) :
    4 * a * b * (s - m ^ 2) ≤ (b - a) ^ 2 * m ^ 2 := by
  have hmult := mul_le_mul_of_nonneg_left hmoment
    (show 0 ≤ 4 * a * b by positivity)
  nlinarith only [hmult, sq_nonneg ((a + b) * m - 2 * a * b)]

private lemma kernel_le_of_chords (hβ : 0 ≤ β) (U U' V V' : SpatialConfig S) :
    wilsonTransferKernel S β U V ≤
      Real.exp (β * ((plaquetteChordSum U U' + plaquetteChordSum V V') / 2 +
        (edgeChordSum U U' + edgeChordSum V V'))) * wilsonTransferKernel S β U' V' := by
  simp only [wilsonTransferKernel, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (spatial_diff_le_chords U U') (show 0 ≤ β / 2 by positivity),
    mul_le_mul_of_nonneg_left (spatial_diff_le_chords V V') (show 0 ≤ β / 2 by positivity),
    mul_le_mul_of_nonneg_left (kinetic_diff_le_chords U U' V V') hβ]

private lemma vacuum_le_of_chords (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (U U' : SpatialConfig S) :
    E.ψ0 U ≤ Real.exp (β * (plaquetteChordSum U U' / 2 + edgeChordSum U U')) * E.ψ0 U' := by
  apply vacuum_le_of_kernel_ratio E
  intro V
  have hp : plaquetteChordSum V V = 0 := by simp [plaquetteChordSum, chordDistance, s3DistSq_self]
  have he : edgeChordSum V V = 0 := by simp [edgeChordSum, chordDistance, s3DistSq_self]
  simpa only [hp, he, add_zero] using kernel_le_of_chords hβ U U' V V

/-- Displacement-sensitive ratio on the stationary Wilson slab. The cost
vanishes with the total displacement on the two slices at fixed coupling. -/
theorem twoSliceDensity_le_of_chords (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (U U' V V' : SpatialConfig S) :
    twoSliceDensity E U V ≤ Real.exp (β * (plaquetteChordSum U U' + plaquetteChordSum V V' +
      2 * (edgeChordSum U U' + edgeChordSum V V'))) * twoSliceDensity E U' V' := by
  have h := twoSliceDensity_le_of_factor_ratios E U U' V V' _ _ _
    (vacuum_le_of_chords hβ E U U') (vacuum_le_of_chords hβ E V V') (kernel_le_of_chords hβ U U' V V')
  rw [show β * (plaquetteChordSum U U' + plaquetteChordSum V V' +
    2 * (edgeChordSum U U' + edgeChordSum V V')) =
    β * (plaquetteChordSum U U' / 2 + edgeChordSum U U') +
    β * ((plaquetteChordSum U U' + plaquetteChordSum V V') / 2 +
      (edgeChordSum U U' + edgeChordSum V V')) +
    β * (plaquetteChordSum V V' / 2 + edgeChordSum V V') by ring]
  exact h

private lemma sum_translate_sites {L : ℕ} [NeZero L]
    (shift : Fin L × Fin L × Fin L) (f : Fin L × Fin L × Fin L → ℝ) :
    (∑ p, f (p + shift)) = ∑ p, f p :=
  Fintype.sum_equiv (Equiv.addRight shift) _ _ fun _ => rfl

/-- On the literal cubic spatial torus, each link occurs four times in the
sum over oriented spatial plaquettes. -/
theorem plaquetteChordSum_eq_four_edgeChordSum {L : ℕ} [NeZero L]
    (U V : SpatialConfig (spatialTorus3D L)) :
    plaquetteChordSum U V = 4 * edgeChordSum U V := by
  let Site := Fin L × Fin L × Fin L
  let F (p : Site) (d : Fin 3) := chordDistance (U (p, d)) (V (p, d))
  have hAdd (p q : Site) : p + q = (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2) := rfl
  have hx (d : Fin 3) : (∑ p : Site, F (p.1 + 1, p.2.1, p.2.2) d) = ∑ p : Site, F p d := by
    simpa [hAdd] using sum_translate_sites (1, 0, 0) (fun p => F p d)
  have hy (d : Fin 3) : (∑ p : Site, F (p.1, p.2.1 + 1, p.2.2) d) = ∑ p : Site, F p d := by
    simpa [hAdd] using sum_translate_sites (0, 1, 0) (fun p => F p d)
  have hz (d : Fin 3) : (∑ p : Site, F (p.1, p.2.1, p.2.2 + 1) d) = ∑ p : Site, F p d := by
    simpa [hAdd] using sum_translate_sites (0, 0, 1) (fun p => F p d)
  unfold plaquetteChordSum edgeChordSum
  change (∑ p : Site × Fin 3, _) = 4 * ∑ e : Site × Fin 3, _
  simp only [Fintype.sum_prod_type (α₁ := Site) (α₂ := Fin 3), Fin.sum_univ_three, spatialTorus3D]
  change (∑ p : Site, ((F p 0 + F (p.1 + 1, p.2.1, p.2.2) 1 +
      F (p.1, p.2.1 + 1, p.2.2) 0 + F p 1) +
    (F p 1 + F (p.1, p.2.1 + 1, p.2.2) 2 +
      F (p.1, p.2.1, p.2.2 + 1) 1 + F p 2) +
    (F p 2 + F (p.1, p.2.1, p.2.2 + 1) 0 +
      F (p.1 + 1, p.2.1, p.2.2) 2 + F p 0))) = 4 * ∑ p : Site, (F p 0 + F p 1 + F p 2)
  simp only [Finset.sum_add_distrib, hx, hy, hz]
  ring

/-- For the stationary cubic Wilson slab the density cost is six times the
sum of all link displacements on the two time slices, in units of `β`. -/
theorem torus_twoSliceDensity_le_of_chords {L : ℕ} [NeZero L] (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U U' V V' : SpatialConfig (spatialTorus3D L)) :
    twoSliceDensity E U V ≤ Real.exp (6 * β * (edgeChordSum U U' + edgeChordSum V V')) *
      twoSliceDensity E U' V' := by
  have h := twoSliceDensity_le_of_chords hβ E U U' V V'
  rw [plaquetteChordSum_eq_four_edgeChordSum, plaquetteChordSum_eq_four_edgeChordSum] at h
  rw [show 6 * β * (edgeChordSum U U' + edgeChordSum V V') =
    β * (4 * edgeChordSum U U' + 4 * edgeChordSum V V' +
      2 * (edgeChordSum U U' + edgeChordSum V V')) by ring]
  exact h

/-- Updating only one destination link costs at most six times its
chordal displacement in units of the bare coupling. -/
theorem torus_twoSliceDensity_update_link_le {L : ℕ} [NeZero L] (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (spatialTorus3D L) β)
    (U V : SpatialConfig (spatialTorus3D L)) (e : (spatialTorus3D L).Edge)
    (g g' : SU2Mat) :
    twoSliceDensity E U (Function.update V e g) ≤
      Real.exp (6 * β * Real.sqrt (s3DistSq g g')) *
        twoSliceDensity E U (Function.update V e g') := by
  classical
  have hsame : edgeChordSum U U = 0 := by
    simp [edgeChordSum, chordDistance, s3DistSq_self]
  have hsingle : edgeChordSum (Function.update V e g) (Function.update V e g') =
      Real.sqrt (s3DistSq g g') := by
    unfold edgeChordSum
    rw [Finset.sum_eq_single e]
    · simp [chordDistance]
    · intro j _ hj
      simp [Function.update_of_ne hj, chordDistance, s3DistSq_self]
    · simp
  simpa only [hsame, hsingle, zero_add] using
    torus_twoSliceDensity_le_of_chords hβ E U U (Function.update V e g) (Function.update V e g')

/-- For a fixed last source slice, varying either destination slice in a
two-step Doob transition costs six times its link displacement in units of
the coupling. The common denominator of the Doob density cancels. -/
theorem torus_twoStepDestinationNumerator_le_of_chords {L : ℕ} [NeZero L]
    (hβ : 0 ≤ β) (E : PrincipalEigenpair (spatialTorus3D L) β)
    (W U U' V V' : SpatialConfig (spatialTorus3D L)) :
    wilsonTransferKernel (spatialTorus3D L) β W U *
        wilsonTransferKernel (spatialTorus3D L) β U V * E.ψ0 V ≤
      Real.exp (6 * β * (edgeChordSum U U' + edgeChordSum V V')) *
        (wilsonTransferKernel (spatialTorus3D L) β W U' *
          wilsonTransferKernel (spatialTorus3D L) β U' V' * E.ψ0 V') := by
  let K := wilsonTransferKernel (spatialTorus3D L) β
  let dU := edgeChordSum U U'
  let dV := edgeChordSum V V'
  have hsame : edgeChordSum W W = 0 := by
    simp [edgeChordSum, chordDistance, s3DistSq_self]
  have hFirst : K W U ≤ Real.exp (3 * β * dU) * K W U' := by
    have h := kernel_le_of_chords hβ W W U U'
    rw [plaquetteChordSum_eq_four_edgeChordSum, plaquetteChordSum_eq_four_edgeChordSum,
      hsame] at h
    convert h using 3
    dsimp [dU]
    ring
  have hSecond : K U V ≤ Real.exp (3 * β * (dU + dV)) * K U' V' := by
    have h := kernel_le_of_chords hβ U U' V V'
    rw [plaquetteChordSum_eq_four_edgeChordSum, plaquetteChordSum_eq_four_edgeChordSum] at h
    convert h using 3
    dsimp [dU, dV]
    ring
  have hLast : E.ψ0 V ≤ Real.exp (3 * β * dV) * E.ψ0 V' := by
    have h := vacuum_le_of_chords hβ E V V'
    rw [plaquetteChordSum_eq_four_edgeChordSum] at h
    convert h using 3
    dsimp [dV]
    ring
  change K W U * K U V * E.ψ0 V ≤ Real.exp (6 * β * (dU + dV)) * (K W U' * K U' V' * E.ψ0 V')
  calc
    _ ≤ (Real.exp (3 * β * dU) * K W U') * (Real.exp (3 * β * (dU + dV)) * K U' V') *
        (Real.exp (3 * β * dV) * E.ψ0 V') := by
      have hK₁ : 0 ≤ K W U' := (wilsonTransferKernel_pos _ _ _ _).le
      have hK₂ : 0 ≤ K U' V' := (wilsonTransferKernel_pos _ _ _ _).le
      have hK : 0 ≤ K U V := (wilsonTransferKernel_pos _ _ _ _).le
      exact mul_le_mul (mul_le_mul hFirst hSecond hK (mul_nonneg (Real.exp_pos _).le hK₁))
        hLast (E.ψ0_pos _).le
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le hK₁) (mul_nonneg (Real.exp_pos _).le hK₂))
    _ = _ := by
      rw [show 6 * β * (dU + dV) = 3 * β * dU + 3 * β * (dU + dV) + 3 * β * dV by ring,
        Real.exp_add, Real.exp_add]
      ring

private lemma chordDistance_conjugated_rotation (A h g : SU2Mat) :
    chordDistance (A⁻¹ * h * A * g) g = chordDistance h 1 := by
  unfold chordDistance
  congr 1
  calc
    _ = s3DistSq (A⁻¹ * h * A) 1 := by simpa using s3DistSq_mul_right (A⁻¹ * h * A) 1 g
    _ = s3DistSq (A⁻¹ * h) A⁻¹ := by simpa using s3DistSq_mul_right (A⁻¹ * h) A⁻¹ A
    _ = s3DistSq h 1 := by simpa using s3DistSq_mul_left A⁻¹ h 1

/-- A finite set of conjugated rotations contributes exactly one copy of the
rotation displacement per changed link, independent of the path prefixes. -/
theorem edgeChordSum_eq_of_rotated_links (U U' : SpatialConfig S) (A : Finset S.Edge)
    (pathPrefix : S.Edge → SU2Mat) (h : SU2Mat)
    (hMove : ∀ e ∈ A, U' e = (pathPrefix e)⁻¹ * h * pathPrefix e * U e)
    (hKeep : ∀ e ∉ A, U' e = U e) :
    edgeChordSum U' U = A.card * Real.sqrt (s3DistSq h 1) := by
  unfold edgeChordSum
  rw [← Finset.sum_subset (Finset.subset_univ A) (fun e _ he => by
    simp [hKeep e he, chordDistance, s3DistSq_self])]
  calc
    _ = ∑ _e ∈ A, Real.sqrt (s3DistSq h 1) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hMove e he]
      exact chordDistance_conjugated_rotation _ _ _
    _ = _ := by simp

/-- A common left rotation of the literal averaging paths left rotates the
regular coarse link. The occurrence of the polar cutoff is explicit. -/
theorem slabBlockStep_eq_of_rotated_paths (L : ℕ) [NeZero L]
    (U U' : SpatialConfig (spatialTorus3D (2 * L)) × SpatialConfig (spatialTorus3D (2 * L)))
    (P : Fin L × Fin L × Fin L) (d : Fin 3) (h : SU2Mat)
    (hPaths : ∀ δ, slabPath L U' P d δ = h * slabPath L U P d δ)
    (hRegular : sqNorm4 (matToQuat (slabRawSum L U P d)) ≠ 0) :
    slabBlockStep L U' (P, d) = h * slabBlockStep L U (P, d) := by
  have hSum : slabRawSum L U' P d = h.val * slabRawSum L U P d := by
    unfold slabRawSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hPaths δ]
    rfl
  change su2MatPolarProj (slabRawSum L U' P d) = h * su2MatPolarProj (slabRawSum L U P d)
  rw [hSum]
  simpa only [show (1 : SU2Mat).val = 1 from rfl, mul_one] using
    su2MatPolarProj_equivariant h (1 : SU2Mat)
    (isCayleyKlein_slabRawSum L U P d) hRegular

/-- A Haar-preserving change of variables carrying good points to bad points
transfers their weighted mass at the proven pointwise density cost. An almost
sure mapping hypothesis allows the polar zero set to be discarded. -/
theorem weighted_good_mass_le_bad {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : X ≃ᵐ X) (hφ : MeasurePreserving φ μ μ)
    (q : X → ℝ) (hq : Integrable q μ) (hq0 : ∀ x, 0 ≤ q x) (cost : ℝ)
    (hCost : ∀ x, q x ≤ Real.exp cost * q (φ x))
    {good bad : Set X} (hGood : MeasurableSet good) (hBad : MeasurableSet bad)
    (hMove : ∀ᵐ x ∂μ, x ∈ good → φ x ∈ bad) :
    Real.exp (-cost) * (∫ x in good, q x ∂μ) ≤ ∫ x in bad, q x ∂μ := by
  rw [← integral_indicator hGood, ← integral_indicator hBad, ← integral_const_mul,
    ← hφ.integral_comp' (bad.indicator q)]
  apply integral_mono_ae ((hq.indicator hGood).const_mul _)
    (hφ.integrable_comp_of_integrable (hq.indicator hBad))
  filter_upwards [hMove] with x hx
  change Real.exp (-cost) * good.indicator q x ≤ bad.indicator q (φ x)
  by_cases hxg : x ∈ good
  · rw [Set.indicator_of_mem hxg, Set.indicator_of_mem (hx hxg)]
    have h := mul_le_mul_of_nonneg_left (hCost x) (Real.exp_pos (-cost)).le
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
  · rw [Set.indicator_of_notMem hxg, mul_zero]
    by_cases hxb : φ x ∈ bad
    · rw [Set.indicator_of_mem hxb]
      exact hq0 (φ x)
    · simp [Set.indicator_of_notMem hxb]

/-- Iterate the good-set mass estimate when each rotation preserves all
previous good events. The recurrence is stated in weighted masses so it can
be applied after the same fixed-exterior normalization at every step. -/
theorem good_mass_le_exp_of_local_rotations (mass : ℕ → ℝ) (cost : ℝ)
    (hnonneg : ∀ n, 0 ≤ mass n) (hStart : mass 0 ≤ 1)
    (hStep : ∀ n, Real.exp (-cost) * mass (n + 1) ≤ mass n - mass (n + 1)) (n : ℕ) :
    mass n ≤ Real.exp (-(Real.exp (-cost) / (1 + Real.exp (-cost))) * n) := by
  let w := Real.exp (-cost)
  let p := w / (1 + w)
  have hden : 0 < 1 + w := by dsimp [w]; positivity
  have next (k : ℕ) : mass (k + 1) ≤ Real.exp (-p) * mass k := by
    have h := hStep k
    change w * mass (k + 1) ≤ mass k - mass (k + 1) at h
    calc
      _ ≤ mass k / (1 + w) := (le_div_iff₀ hden).2 (by linarith)
      _ = (1 - p) * mass k := by dsimp [p]; field_simp; ring
      _ ≤ Real.exp (-p) * mass k :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-p)]) (hnonneg k)
  change mass n ≤ Real.exp (-p * n)
  induction n with
  | zero => simpa using hStart
  | succ n ih =>
      calc
        _ ≤ Real.exp (-p) * mass n := next n
        _ ≤ Real.exp (-p) * Real.exp (-p * n) := mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Weighted cap mass on one fibre, before division by its normalizer. Taking
`μ` as the product Haar law on the selected link coordinates gives the local
finite-energy probability bound for any measurable cap product. -/
theorem fibre_setIntegral_ge_of_eq_outside {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {B : Set X} (hB : MeasurableSet B)
    (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (A : Finset S.Edge)
    (U V : X → SpatialConfig S)
    (hU : ∀ x y e, e ∉ A → U x e = U y e)
    (hV : ∀ x y e, e ∉ A → V x e = V y e)
    (hint : Integrable (fun x => twoSliceDensity E (U x) (V x)) μ) :
    Real.exp (-(β * (4 * (incidentPlaquettes S A).card + 6 * A.card))) *
        μ.real B * (∫ x, twoSliceDensity E (U x) (V x) ∂μ) ≤
      ∫ x in B, twoSliceDensity E (U x) (V x) ∂μ := by
  let c : ℝ := β * (4 * (incidentPlaquettes S A).card + 6 * A.card)
  let q : X → ℝ := fun x => twoSliceDensity E (U x) (V x)
  have hmean (x : X) : (∫ y, q y ∂μ) ≤ Real.exp c * q x := by
    simpa using integral_mono hint (integrable_const (Real.exp c * q x))
      (fun y => twoSliceDensity_le_of_eq_outside hβ E A (U y) (U x) (V y) (V x)
        (hU y x) (hV y x))
  have hB' : μ.real B * (∫ y, q y ∂μ) ≤ Real.exp c * (∫ x in B, q x ∂μ) := by
    calc
      _ = ∫ _x in B, (∫ y, q y ∂μ) ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, Real.exp c * q x ∂μ :=
        setIntegral_mono_on (integrable_const _).integrableOn
          (hint.const_mul _).integrableOn hB fun x _ => hmean x
      _ = _ := integral_const_mul _ _
  change Real.exp (-c) * μ.real B * (∫ y, q y ∂μ) ≤ ∫ x in B, q x ∂μ
  calc
    _ = Real.exp (-c) * (μ.real B * (∫ y, q y ∂μ)) := mul_assoc _ _ _
    _ ≤ Real.exp (-c) * (Real.exp c * (∫ x in B, q x ∂μ)) :=
      mul_le_mul_of_nonneg_left hB' (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; simp

open MathIR.YM.SU2WilsonNestedBlockingInstantiation

/-- Positive longitudinal links rotated on a single slice. -/
def originXYControl (L : ℕ) [NeZero L] (e : (spatialTorus3D (2 * L)).Edge) : Prop :=
  e.2 = 0 ∧ e.1.1.val = 1 ∧ e.1.2.1.val ≤ 1 ∧ e.1.2.2.val ≤ 1

/-- The rotated link set has four elements per slice. -/
theorem originXYControl_card (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    Nat.card {e // originXYControl L e} = 4 := by
  classical
  have hFine : 1 < 2 * L := by omega
  let controls : (Fin 2 × Fin 2) ≃ {e // originXYControl L e} :=
    { toFun := fun yz =>
        ⟨((⟨1, hFine⟩, ⟨yz.1.val, by omega⟩, ⟨yz.2.val, by omega⟩), 0),
          ⟨rfl, rfl, Nat.le_of_lt_succ yz.1.isLt, Nat.le_of_lt_succ yz.2.isLt⟩⟩
      invFun := fun e => (⟨e.val.1.2.1.val, by have := e.property.2.2.1; omega⟩,
        ⟨e.val.1.2.2.val, by have := e.property.2.2.2; omega⟩)
      left_inv := fun _ => rfl
      right_inv := fun e => Subtype.ext (Prod.ext
        (Prod.ext (Fin.ext e.property.2.1.symm) (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
        e.property.1.symm) }
  rw [← Nat.card_congr controls, Nat.card_eq_fintype_card]
  decide

private def originXYEntryPrefix (L : ℕ) [NeZero L] (U : SpatialConfig (spatialTorus3D (2 * L)))
    (y z : Fin (2 * L)) : SU2Mat :=
  (if y.val = 1 then U ((0, 0, 0), 1) else 1) *
    (if z.val = 1 then U ((0, y, 0), 2) else 1) * U ((0, y, z), 0)

/-- The three prefix links start at fine coordinate `x = 0`, outside the
controls at `x = 1`. Fixing the exterior therefore fixes every multiplier. -/
private theorem originXYEntryPrefix_eq_of_exterior (L : ℕ) [NeZero L]
    (U V : SpatialConfig (spatialTorus3D (2 * L)))
    (hExterior : ∀ e, ¬ originXYControl L e → U e = V e) (y z : Fin (2 * L)) :
    originXYEntryPrefix L U y z = originXYEntryPrefix L V y z := by
  have hY := hExterior ((0, 0, 0), 1) (by simp [originXYControl])
  have hZ := hExterior ((0, y, 0), 2) (by simp [originXYControl])
  have hX := hExterior ((0, y, z), 0) (by simp [originXYControl])
  simp only [originXYEntryPrefix, hY, hZ, hX]

/-- On each slice rotate the four second longitudinal links at fine sites
`(1, y, z)`, where `y` and `z` are zero or one. The conjugator uses exterior links. -/
def rotateOriginXY (L : ℕ) [NeZero L] (h : SU2Mat)
    (U : SpatialConfig (spatialTorus3D (2 * L))) : SpatialConfig (spatialTorus3D (2 * L)) := by
  classical
  exact fun e => if originXYControl L e then
    let A := originXYEntryPrefix L U e.1.2.1 e.1.2.2
    A⁻¹ * h * A * U e
  else U e

-- The symbolic mod bounds are used in different Boolean-offset branches.
set_option linter.unusedSimpArgs false in
theorem slabPath_originX_rotate (L : ℕ) [NeZero L] (hL : 2 ≤ L) (h : SU2Mat)
    (U V : SpatialConfig (spatialTorus3D (2 * L))) (δ : Bool × Bool × Bool) :
    slabPath L (rotateOriginXY L h U, rotateOriginXY L h V) (0, 0, 0) 0 δ =
      h * slabPath L (U, V) (0, 0, 0) 0 δ := by
  rcases δ with ⟨a, b, t⟩
  have h₁ : 1 < 2 * L := by omega
  have h₂ : 2 < 2 * L := by omega
  cases a <;> cases b <;> cases t <;>
    simp [slabPath, scaleSite, scaleCoord, shiftSite, transAxis1, transAxis2,
      boolToNat, stepOpt, rotateOriginXY, originXYControl, originXYEntryPrefix, Fin.ofNat, Fin.val_add,
      Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂]
  all_goals group

set_option linter.unusedSimpArgs false in
theorem slabPath_originXY_other_fixed (L : ℕ) [NeZero L] (hL : 2 ≤ L) (h : SU2Mat)
    (U V : SpatialConfig (spatialTorus3D (2 * L))) (δ : Bool × Bool × Bool) :
    let R := (rotateOriginXY L h U, rotateOriginXY L h V)
    slabPath L R (1, 0, 0) 1 δ = slabPath L (U, V) (1, 0, 0) 1 δ ∧
    slabPath L R (0, 1, 0) 0 δ = slabPath L (U, V) (0, 1, 0) 0 δ ∧
    slabPath L R (0, 0, 0) 1 δ = slabPath L (U, V) (0, 0, 0) 1 δ := by
  rcases δ with ⟨a, b, t⟩
  have hc : 1 < L := by omega
  have h₁ : 1 < 2 * L := by omega
  have h₂ : 2 < 2 * L := by omega
  have h₃ : 3 < 2 * L := by omega
  cases a <;> cases b <;> cases t <;>
    simp [slabPath, scaleSite, scaleCoord, shiftSite, transAxis1, transAxis2, boolToNat,
      stepOpt, rotateOriginXY, originXYControl, Fin.ofNat, Fin.val_add, Fin.val_natCast,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₃]

/-- The literal origin `xy` plaquette holonomy rotates on the regular polar
branch. All three other edges are unchanged even at their polar cutoff. -/
theorem plaqHolonomy_originXY_rotate (L : ℕ) [NeZero L] (hL : 2 ≤ L) (h : SU2Mat)
    (U V : SpatialConfig (spatialTorus3D (2 * L)))
    (hRegular : sqNorm4 (matToQuat (slabRawSum L (U, V) (0, 0, 0) 0)) ≠ 0) :
    plaqHolonomy (spatialTorus3D L)
        (slabBlockStep L (rotateOriginXY L h U, rotateOriginXY L h V)) ((0, 0, 0), 0) =
      h * plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U, V)) ((0, 0, 0), 0) := by
  let R := (rotateOriginXY L h U, rotateOriginXY L h V)
  have hBottom := slabBlockStep_eq_of_rotated_paths L (U, V) R (0, 0, 0) 0 h
    (slabPath_originX_rotate L hL h U V) hRegular
  have unchanged (P : Fin L × Fin L × Fin L) (d : Fin 3)
      (hp : ∀ δ, slabPath L R P d δ = slabPath L (U, V) P d δ) :
      slabBlockStep L R (P, d) = slabBlockStep L (U, V) (P, d) := by
    simp only [slabBlockStep, slabRawSum, hp]
  have hRight := unchanged (1, 0, 0) 1 fun δ => (slabPath_originXY_other_fixed L hL h U V δ).1
  have hTop := unchanged (0, 1, 0) 0 fun δ => (slabPath_originXY_other_fixed L hL h U V δ).2.1
  have hLeft := unchanged (0, 0, 0) 1 fun δ => (slabPath_originXY_other_fixed L hL h U V δ).2.2
  change slabBlockStep L R ((0, 0, 0), 0) * slabBlockStep L R ((0 + 1, 0, 0), 1) *
      (slabBlockStep L R ((0, 0 + 1, 0), 0))⁻¹ * (slabBlockStep L R ((0, 0, 0), 1))⁻¹ =
    h * (slabBlockStep L (U, V) ((0, 0, 0), 0) * slabBlockStep L (U, V) ((0 + 1, 0, 0), 1) *
      (slabBlockStep L (U, V) ((0, 0 + 1, 0), 0))⁻¹ * (slabBlockStep L (U, V) ((0, 0, 0), 1))⁻¹)
  simp only [zero_add, hBottom, hRight, hTop, hLeft, mul_assoc]

/-- A rotation whose chord exceeds twice the good-set radius sends each
regular good origin plaquette to the strict bad set. -/
theorem originXY_rotation_creates_defect (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (h : SU2Mat) (U V : SpatialConfig (spatialTorus3D (2 * L))) {ε : ℝ}
    (hRegular : sqNorm4 (matToQuat (slabRawSum L (U, V) (0, 0, 0) 0)) ≠ 0)
    (hLarge : 2 * Real.sqrt (2 * ε) < Real.sqrt (s3DistSq h 1))
    (hGood : 1 - halfReTr
      (plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U, V)) ((0, 0, 0), 0)) ≤ ε) :
    ε < 1 - halfReTr (plaqHolonomy (spatialTorus3D L)
      (slabBlockStep L (rotateOriginXY L h U, rotateOriginXY L h V)) ((0, 0, 0), 0)) := by
  rw [plaqHolonomy_originXY_rotate L hL h U V hRegular]
  let Q := plaqHolonomy (spatialTorus3D L) (slabBlockStep L (U, V)) ((0, 0, 0), 0)
  change 1 - halfReTr Q ≤ ε at hGood
  have hGoodDist : Real.sqrt (s3DistSq Q 1) ≤ Real.sqrt (2 * ε) := by
    rw [s3DistSq_one_eq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hTriangle := sqrt_s3DistSq_triangle h (h * Q) 1
  have hSym : s3DistSq (1 : SU2Mat) Q = s3DistSq Q 1 := by
    unfold s3DistSq sqNorm4
    ring
  have hDist : s3DistSq h (h * Q) = s3DistSq Q 1 := by
    simpa only [mul_one, hSym] using s3DistSq_mul_left h (1 : SU2Mat) Q
  rw [hDist] at hTriangle
  change ε < 1 - halfReTr (h * Q)
  by_contra! hBad
  have hBadDist : Real.sqrt (s3DistSq (h * Q) 1) ≤ Real.sqrt (2 * ε) := by
    rw [s3DistSq_one_eq]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- The rotation multipliers are fixed by the exterior on each product fibre. -/
theorem fixed_prefix_rotation_preserves_haar {ι : Type*} [Fintype ι]
    (pathPrefix : ι → SU2Mat) (h : SU2Mat) :
    MeasurePreserving (fun (U : ι → SU2Mat) i => (pathPrefix i)⁻¹ * h * pathPrefix i * U i)
      (Measure.pi fun _ : ι => su2Haar) (Measure.pi fun _ : ι => su2Haar) :=
  measurePreserving_mul_left (Measure.pi fun _ : ι => su2Haar)
    (fun i => (pathPrefix i)⁻¹ * h * pathPrefix i)

local instance (L : ℕ) [NeZero L] : Fintype {e // originXYControl L e} :=
  Fintype.ofFinite _

/-- The concrete control links carry product Haar for each choice of
exterior completion, and the resulting fibre map is independent of its
values at the controlled coordinates. -/
theorem originXY_rotation_fibre (L : ℕ) [NeZero L] (h : SU2Mat)
    (U V : SpatialConfig (spatialTorus3D (2 * L)))
    (hExterior : ∀ e, ¬ originXYControl L e → U e = V e) :
    let μ := Measure.pi fun _ : {e // originXYControl L e} => su2Haar
    let φ := fun (W : {e // originXYControl L e} → SU2Mat) e =>
      let A := originXYEntryPrefix L U e.val.1.2.1 e.val.1.2.2
      A⁻¹ * h * A * W e
    MeasurePreserving φ μ μ ∧
      ∀ e, φ (fun f => V f.val) e = rotateOriginXY L h V e.val := by
  dsimp only
  constructor
  · exact fixed_prefix_rotation_preserves_haar
      (fun (e : {e // originXYControl L e}) => originXYEntryPrefix L U e.val.1.2.1 e.val.1.2.2) h
  · intro e
    simp only [rotateOriginXY, if_pos e.property,
      originXYEntryPrefix_eq_of_exterior L U V hExterior]

/-- A singleton is contained in a half-trace level set of zero Haar mass. -/
theorem su2Haar_singleton_eq_zero (U : SU2Mat) : su2Haar {U} = 0 := by
  apply le_antisymm _ zero_le
  calc
    _ ≤ su2Haar (halfReTr ⁻¹' {halfReTr U}) := measure_mono (by simp)
    _ = weylSemicircleMeasure {halfReTr U} := by
      rw [← map_halfReTr_su2Haar, Measure.map_apply measurable_halfReTr (measurableSet_singleton _)]
    _ = 0 := by
      rw [weylSemicircleMeasure, withDensity_apply _ (measurableSet_singleton _)]
      simp

/-- With the three frozen paths equal to the identity on both slices,
the private controls with coordinates `(r,t)` and `(r,-t)` have
single-slice raw sums `(3+r,±t)`. Their normalized real inner product
has a defect whose quadratic term is exactly `t²/8`. -/
theorem flat_private_temporal_defect_remainder {r t : ℝ}
    (hr : 0 ≤ r) (hunit : r ^ 2 + t ^ 2 = 1) :
    (1 - (((3 + r) ^ 2 - t ^ 2) / ((3 + r) ^ 2 + t ^ 2))) - t ^ 2 / 8 =
      3 * t ^ 4 / (4 * (10 + 6 * r) * (1 + r)) := by
  let D := (3 + r) ^ 2 + t ^ 2
  have hD : D = 10 + 6 * r := by dsimp [D]; nlinarith only [hunit]
  have hpos : 0 < D := by rw [hD]; positivity
  have hT : 1 - ((3 + r) ^ 2 - t ^ 2) / D = 2 * t ^ 2 / D := by
    apply (eq_div_iff hpos.ne').2
    rw [sub_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
    dsimp [D]
    ring
  change (1 - ((3 + r) ^ 2 - t ^ 2) / D) - t ^ 2 / 8 = _
  rw [hT]
  have hdiff : 2 * t ^ 2 / D - t ^ 2 / 8 = 3 * t ^ 2 * (1 - r) / (4 * D) := by
    rw [hD]
    have hd : (10 + 6 * r : ℝ) ≠ 0 := by positivity
    field_simp [hd]
    ring
  have hfactor : (1 - r) * (1 + r) = t ^ 2 := by nlinarith only [hunit]
  rw [hdiff, ← hD]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  calc
    (3 * t ^ 2 * (1 - r)) * (4 * D * (1 + r)) =
        (12 * D * t ^ 2) * ((1 - r) * (1 + r)) := by ring
    _ = (3 * t ^ 4) * (4 * D) := by rw [hfactor]; ring

/-- The imaginary component of the flat relative temporal polar link along
a unit tangent has derivative `1/2` in the private coordinate at zero. -/
theorem flat_private_temporal_imag_hasDerivAt :
    HasDerivAt
      (fun t : ℝ => 2 * (3 + Real.sqrt (1 - t ^ 2)) * t /
        (10 + 6 * Real.sqrt (1 - t ^ 2))) (1 / 2) 0 := by
  have hrarg : HasDerivAt (fun t : ℝ => 1 - t ^ 2) 0 0 := by
    have h (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2)
        (0 - (2 : ℕ) * x ^ (2 - 1) * 1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)
    simpa using h 0
  have hr : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) 0 0 := by
    have hne : (1 : ℝ) - 0 ^ 2 ≠ 0 := by norm_num
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hne).comp 0 hrarg
  have hnum := (((hasDerivAt_const (0 : ℝ) (3 : ℝ)).add hr).const_mul 2).mul
    (hasDerivAt_id (0 : ℝ))
  have hden := (hasDerivAt_const (0 : ℝ) (10 : ℝ)).add (hr.const_mul 6)
  have hne : (10 : ℝ) + 6 * Real.sqrt (1 - 0 ^ 2) ≠ 0 := by norm_num
  have hquot := hnum.div hden hne
  change HasDerivAt (fun t : ℝ => 2 * (3 + Real.sqrt (1 - t ^ 2)) * t /
    (10 + 6 * Real.sqrt (1 - t ^ 2))) _ 0 at hquot
  exact hquot.congr_deriv (by norm_num [id, Pi.add_apply])

/-- The symmetrized Wilson plaquette product retains only even orders in
the four half-differences. The factors remain in their plaquette order. -/
theorem symmetric_plaquette_products
    (m₀ m₁ m₂ m₃ d₀ d₁ d₂ d₃ : Matrix (Fin 2) (Fin 2) ℂ) :
    (m₀ + d₀) * (m₁ + d₁) * (m₂ + d₂) * (m₃ + d₃) +
      (m₀ - d₀) * (m₁ - d₁) * (m₂ - d₂) * (m₃ - d₃) =
    2 • (m₀ * m₁ * m₂ * m₃ +
      d₀ * d₁ * m₂ * m₃ + d₀ * m₁ * d₂ * m₃ + d₀ * m₁ * m₂ * d₃ +
      m₀ * d₁ * d₂ * m₃ + m₀ * d₁ * m₂ * d₃ + m₀ * m₁ * d₂ * d₃ +
      d₀ * d₁ * d₂ * d₃) := by
  rw [two_nsmul]
  noncomm_ring

/-- A forward displacement of at most three fine sites stays in the same
four-site cube column or moves to its cyclic successor. -/
theorem cubeColumn_add_small {m x step : ℕ} (hx : x < 4 * m) (hstep : step ≤ 3) :
    ((x + step) % (4 * m)) / 4 = x / 4 ∨
      ((x + step) % (4 * m)) / 4 = (x / 4 + 1) % m := by
  by_cases hnowrap : x + step < 4 * m
  · rw [Nat.mod_eq_of_lt hnowrap]
    by_cases hsame : (x + step) / 4 = x / 4
    · exact Or.inl hsame
    · right
      have hnext : (x + step) / 4 = x / 4 + 1 := by omega
      have hnext_lt : x / 4 + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hnext_lt, hnext]
  · have hwrap : 4 * m ≤ x + step := by omega
    have htail : x + step - 4 * m < 4 * m := by omega
    rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt htail]
    right
    have hlast : x / 4 + 1 = m := by omega
    rw [hlast, Nat.mod_self]
    omega

/-- Bounding box for a selected coarse `xy` plaquette's two-slice stencil. -/
def stencilBox {m : ℕ} (tag : Fin m × Fin m × Fin (2 * m)) :
    Set (Fin (4 * m) × Fin (4 * m) × Fin (4 * m)) :=
  {x | 4 * tag.1.val ≤ x.1.val ∧ x.1.val < 4 * (tag.1.val + 1) ∧
    4 * tag.2.1.val ≤ x.2.1.val ∧ x.2.1.val < 4 * (tag.2.1.val + 1) ∧
    2 * tag.2.2.val ≤ x.2.2.val ∧ x.2.2.val < 2 * (tag.2.2.val + 1)}

theorem disjoint_stencilBox {m : ℕ} {a b : Fin m × Fin m × Fin (2 * m)} (hab : a ≠ b) :
    Disjoint (stencilBox a) (stencilBox b) := by
  rw [Set.disjoint_left]
  intro x ha hb
  simp only [stencilBox, Set.mem_setOf_eq] at ha hb
  rcases ha with ⟨ha₀, ha₁, ha₂, ha₃, ha₄, ha₅⟩
  rcases hb with ⟨hb₀, hb₁, hb₂, hb₃, hb₄, hb₅⟩
  exact hab (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem stencilTagCard (m : ℕ) :
    32 * Fintype.card (Fin m × Fin m × Fin (2 * m)) = (4 * m) ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

end
end MathIR.YM.SU2SlabLocalDensityRatio

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.pinned_pair_kernel_le_of_defects
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.twoSliceDensity_le_of_eq_outside

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.fibre_setIntegral_ge_of_eq_outside

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.twoSliceDensity_le_of_chords

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.slabBlockStep_eq_of_rotated_paths
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.weighted_good_mass_le_bad

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.torus_twoSliceDensity_le_of_chords

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.good_mass_le_exp_of_local_rotations

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.edgeChordSum_eq_of_rotated_links

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.plaqHolonomy_originXY_rotate
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.fixed_prefix_rotation_preserves_haar
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.su2Haar_singleton_eq_zero
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.disjoint_stencilBox
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.stencilTagCard
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.originXY_rotation_creates_defect
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.originXYControl_card
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.originXY_rotation_fibre

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.torus_twoSliceDensity_update_link_le

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.torus_twoStepDestinationNumerator_le_of_chords

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.cubeColumn_add_small

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.flat_private_temporal_defect_remainder
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.flat_private_temporal_imag_hasDerivAt
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.symmetric_plaquette_products

#print axioms MathIR.YM.SU2SlabLocalDensityRatio.kinetic_start_tilt_bounds
#print axioms MathIR.YM.SU2SlabLocalDensityRatio.likelihood_relativeVariance_bound
