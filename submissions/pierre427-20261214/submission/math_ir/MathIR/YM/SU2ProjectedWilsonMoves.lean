import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import MathIR.YM.SU2FourLinkBCHHessianPerturbationBridge
import MathIR.YM.SU2SlabConfined4DBlockingBridge
import MathIR.YM.SU2MultiSliceFiberTemporalGainBridge
import MathIR.YM.SU2LocalAdditiveBlockAbsorptionBridge

/-!
# Coverage by projected coordinate layout directions

A layout subspace is the image of its coordinate mask under orthogonal
projection to the supported transverse space. Even when a mask itself does
not preserve transversality, the projected layout directions cover the
transverse gradient, with no scale-dependent loss.

what_it_does_not_establish:
The construction of the leaf diffusion as a measurable kernel across
different leaves, a reverse comparison, or a physical-time absorption bound
for the predictor from the anchors and polar field themselves.
-/

set_option autoImplicit false

open scoped BigOperators RealInnerProductSpace

namespace MathIR.YM.SU2ProjectedWilsonMoves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The norm of a coordinate component is bounded by the norm of the
gradient projected to the corresponding transverse layout directions. -/
theorem mask_norm_le_projected_layout
    (V M W : Submodule ℝ E)
    [V.HasOrthogonalProjection] [M.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (v : E) (hv : v ∈ V)
    (hw : V.starProjection (M.starProjection v) ∈ W) :
    ‖M.starProjection v‖ ≤ ‖W.starProjection v‖ := by
  let z := M.starProjection v
  let y := V.starProjection z
  have hy : y ∈ W := hw
  have hm : ⟪v, z⟫ = ‖z‖ ^ 2 := by
    change ⟪v, M.starProjection v⟫ = ‖M.starProjection v‖ ^ 2
    rw [← M.inner_starProjection_left_eq_right]
    simpa only [RCLike.re_to_real, M.starProjection_apply v, Submodule.coe_norm] using
      M.re_inner_starProjection_eq_normSq v
  have hp : ⟪W.starProjection v, y⟫ = ‖z‖ ^ 2 := by
    rw [W.inner_starProjection_left_eq_right, W.starProjection_eq_self_iff.mpr hy]
    change ⟪v, V.starProjection z⟫ = _
    rw [← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.mpr hv, hm]
  have hbound : ‖z‖ ^ 2 ≤ ‖W.starProjection v‖ * ‖z‖ := by
    rw [← hp]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le z) (norm_nonneg _))
  by_cases hzero : ‖z‖ = 0
  · change ‖z‖ ≤ _
    simp [hzero]
  · have hpos := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzero)
    exact le_of_mul_le_mul_right (by simpa [pow_two] using hbound) hpos

/-- Mask coverage carries over to the projected subspaces, with constant one. -/
theorem projected_layout_sum_sq_ge
    {I : Type*} [Fintype I] (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (M W : I → Submodule ℝ E) [∀ i, (M i).HasOrthogonalProjection]
    [∀ i, (W i).HasOrthogonalProjection]
    (v : E) (hv : v ∈ V)
    (hw : ∀ i, V.starProjection ((M i).starProjection v) ∈ W i)
    (hcover : ‖v‖ ^ 2 ≤ ∑ i, ‖(M i).starProjection v‖ ^ 2) :
    ‖v‖ ^ 2 ≤ ∑ i, ‖(W i).starProjection v‖ ^ 2 := by
  refine hcover.trans (Finset.sum_le_sum fun i _ => ?_)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (mask_norm_le_projected_layout V (M i) (W i) v hv (hw i)) 2

open MathIR.YM.OsterwalderSeiler
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2SlabConfined4DBlocking
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR
open MathIR.YM.SU2ThreeSliceTemporalComparator
open MathIR.YM.SU2LocalAdditiveBlockAbsorption

/-- Agreeing on the positive-link bases of the actual eight slab paths
preserves the literal polar output, including the zero-sum branch. -/
theorem slabBlockStep_eq_of_base_agreement
    (N : ℕ) [NeZero N]
    (S T : SpatialConfig (spatialTorus3D (2 * N)) × SpatialConfig (spatialTorus3D (2 * N)))
    (q : Fin N × Fin N × Fin N) (d : Fin 3)
    (h : ∀ (a b t : Bool),
      let p₀ := scaleSite 2 N q
      let p₁ := shiftSite p₀ d 2
      let r₀ := shiftSite p₀ (transAxis1 d) (boolToNat a)
      let r₁ := shiftSite p₁ (transAxis1 d) (boolToNat a)
      let s := shiftSite r₀ (transAxis2 d) (boolToNat b)
      ∀ z ∈ [p₀, r₀, s, shiftSite s d 1, p₁, r₁], ∀ axis : Fin 3,
        (if t then S.2 else S.1) (z, axis) = (if t then T.2 else T.1) (z, axis)) :
    slabBlockStep N S (q, d) = slabBlockStep N T (q, d) := by
  suffices slabRawSum N S q d = slabRawSum N T q d by
    unfold slabBlockStep
    rw [this]
  unfold slabRawSum
  apply Finset.sum_congr rfl
  rintro ⟨a, b, t⟩ _
  apply congrArg MathIR.Bridge.CompactGroupOSInstantiation.SU2Mat.val
  let p₀ := scaleSite 2 N q
  let p₁ := shiftSite p₀ d 2
  let r₀ := shiftSite p₀ (transAxis1 d) (boolToNat a)
  let r₁ := shiftSite p₁ (transAxis1 d) (boolToNat a)
  let s := shiftSite r₀ (transAxis2 d) (boolToNat b)
  have h₀ := h a b t p₀ (by simp [p₀]) (transAxis1 d)
  have h₁ := h a b t r₀ (by simp [r₀, p₀]) (transAxis2 d)
  have h₂ := h a b t s (by simp [s, r₀, p₀]) d
  have h₃ := h a b t (shiftSite s d 1) (by simp [s, r₀, p₀]) d
  have h₄ := h a b t p₁ (by simp [p₁, p₀]) (transAxis1 d)
  have h₅ := h a b t r₁ (by simp [r₁, p₁, p₀]) (transAxis2 d)
  simp only [p₀, p₁, r₀, r₁, s] at h₀ h₁ h₂ h₃ h₄ h₅
  simp only [slabPath, stepOpt, h₀, h₁, h₂, h₃, h₄, h₅]

open MathIR.YM.SU2TwoNeighborPinnedHessianConvexity
open MathIR.YM.SU2FourLinkBCHHessianPerturbation
open MathIR.YM.SU2VolumeUniformHaarJacobianConvexity

/-- Sum the verified four-link Wilson Hessians and the exponential Haar
Jacobian on a supported direction. A six-slot incidence bound and a
quadratic transverse floor suffice on a near-identity chart. Coordinates
pinned outside the active links are included with zero variation. -/
theorem wilson_chart_hessian_ge
    {P L : Type*} [Fintype P] [Fintype L]
    (a b c d : P → L) (x v : L → Vec3) (β δ flatFloor : ℝ)
    (hβ : 0 ≤ β) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hx : ∀ e, vec3Norm (x e) ≤ δ)
    (hincidence : (∑ p, (vec3NormSq (v (a p)) + vec3NormSq (v (b p)) +
      vec3NormSq (v (c p)) + vec3NormSq (v (d p)))) ≤ 6 * ∑ e, vec3NormSq (v e))
    (hflat : flatFloor * (∑ e, vec3NormSq (v e)) ≤
      ∑ p, vec3NormSq (v (a p) + v (b p) - v (c p) - v (d p))) :
    (β * (flatFloor - 294 * δ) + 2 / 3) * (∑ e, vec3NormSq (v e)) ≤
      β * (∑ p, wilsonPlaqHessian4 (x (a p)) (x (b p)) (x (c p)) (x (d p))
        (v (a p)) (v (b p)) (v (c p)) (v (d p))) + multiLinkHaarJacHessian x v := by
  let normSlot (p : P) := vec3NormSq (v (a p)) + vec3NormSq (v (b p)) +
    vec3NormSq (v (c p)) + vec3NormSq (v (d p))
  let flat (p : P) := vec3NormSq (v (a p) + v (b p) - v (c p) - v (d p))
  let chart (p : P) := wilsonPlaqHessian4 (x (a p)) (x (b p)) (x (c p)) (x (d p))
    (v (a p)) (v (b p)) (v (c p)) (v (d p))
  have hlocal (p : P) : flat p ≤ chart p + 49 * δ * normSlot p := by
    have hp := wilsonPlaqHessian4_sub_quad_bound (hx (a p)) (hx (b p)) (hx (c p))
      (hx (d p)) hδ (v (a p)) (v (b p)) (v (c p)) (v (d p))
    rw [quadPlaqHessian4_eq, abs_le] at hp
    have hlow := hp.1
    change flat p ≤ chart p + _
    change -(49 * δ * normSlot p) ≤ chart p - flat p at hlow
    linarith
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => hlocal p)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have herr := mul_le_mul_of_nonneg_left hincidence (show 0 ≤ 49 * δ by positivity)
  have hchart : (flatFloor - 294 * δ) * (∑ e, vec3NormSq (v e)) ≤ ∑ p, chart p := by
    change (49 * δ) * (∑ p, normSlot p) ≤ _ at herr
    change _ ≤ ∑ p, flat p at hflat
    linarith [hflat, hsum, herr]
  have hrad (e : L) : vec3Norm (x e) < Real.pi :=
    (hx e).trans_lt (hδ.trans_lt (by linarith [Real.pi_gt_three]))
  have hhaar := multiLinkHaarJacHessian_ge_two_thirds hrad v
  have hwilson := mul_le_mul_of_nonneg_left hchart hβ
  rw [add_mul, mul_assoc]
  exact add_le_add hwilson hhaar

#print axioms projected_layout_sum_sq_ge
#print axioms slabBlockStep_eq_of_base_agreement
#print axioms wilson_chart_hessian_ge

section AnchoredSlab

open MeasureTheory ProbabilityTheory Filter
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.VacuumThreeSliceLawWitness
open MathIR.YM.SU2SlabConfined4DBlocking
open MathIR.YM.SU2MultiSliceFiberTemporalGain
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2MultiscaleEigenDyadicCompression
open MathIR.YM.SU2ExitAssistedPoincareAndSlabHGR
open MathIR.YM.SU2ThreeSliceTemporalComparator
open MathIR.YM.SU2LocalAdditiveBlockAbsorption

noncomputable section

variable {L : ℕ} [NeZero L] {β : ℝ}

local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S
local notation "Obs" => BoundedMeasurableObs Cfg

private theorem integral_slab_snoc (P : PrincipalEigenpair S β) (n : ℕ)
    {f : (Fin (n + 2) → Cfg) → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ p, |f p| ≤ C) :
    (∫ p, f p ∂slabPathMeasure P (n + 1)) =
      ∫ p, (∫ U, f (Fin.snoc p U) ∂doobKernelK P (p (Fin.last n))) ∂slabPathMeasure P n := by
  let κ := (doobKernelK P).comap (fun p : Fin (n + 1) → Cfg => p (Fin.last n)) (measurable_pi_apply (Fin.last n))
  change (∫ p, f p ∂(slabPathMeasure P n ⊗ₘ κ).map (fun q => Fin.snoc q.1 q.2)) = _
  rw [integral_map (measurable_fin_snoc n).aemeasurable hf.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := hf_bdd
  have hint : Integrable (fun q => f (Fin.snoc q.1 q.2)) (slabPathMeasure P n ⊗ₘ κ) :=
    Integrable.of_bound (hf.comp (measurable_fin_snoc n)).aestronglyMeasurable C
      (Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hC (Fin.snoc p.1 p.2))
  rw [Measure.integral_compProd hint]
  rfl

/-- A left anchor and a slice at distance `i` inside the full stationary
Wilson slab have exactly the stationary `P^i` pairing. Padding the slab on
the right leaves this marginal unchanged. -/
theorem integral_slab_anchor_slice (P : PrincipalEigenpair S β) (n : ℕ)
    (i : Fin (n + 1)) (g f : Obs) :
    (∫ p, g (p 0) * f (p i) ∂slabPathMeasure P n) =
      ∫ U, g U * ((doobMarkovOp P)^[i.val] f) U ∂groundStateMeasure P := by
  induction n generalizing f with
  | zero =>
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    unfold slabPathMeasure
    have hm : Measurable (fun p : Fin 1 → Cfg => g (p 0) * f (p 0)) :=
      (g.measurable'.comp (measurable_pi_apply 0)).mul
        (f.measurable'.comp (measurable_pi_apply 0))
    have hc : Measurable (fun (U : Cfg) (_ : Fin 1) => U) :=
      measurable_pi_lambda _ fun _ => measurable_id
    exact integral_map (μ := groundStateMeasure P) hc.aemeasurable hm.aestronglyMeasurable
  | succ n ih =>
    obtain ⟨Cg, hg⟩ := g.bounded'
    obtain ⟨Cf, hf⟩ := f.bounded'
    have hi := integral_slab_snoc P n (f := fun p => g (p 0) * f (p i))
      ((g.measurable'.comp (measurable_pi_apply 0)).mul
        (f.measurable'.comp (measurable_pi_apply i)))
      ⟨Cg * Cf, fun p => by
        rw [abs_mul]
        change |g.toFun (p 0)| * |f.toFun (p i)| ≤ Cg * Cf
        exact mul_le_mul (hg (p 0)) (hf (p i)) (abs_nonneg _) ((abs_nonneg _).trans (hg (p 0)))⟩
    rw [hi]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last]
      have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      simp_rw [hzero, Fin.snoc_castSucc, Fin.snoc_last, integral_const_mul, integral_doobKernelK]
      rw [ih (Fin.last n) (doobMarkovOp P f)]
      simp only [Fin.val_last, Function.iterate_succ_apply]
    · have hzero : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
      simp_rw [hzero, Fin.snoc_castSucc, integral_const, probReal_univ, one_smul]
      exact ih j f

/-- Prediction from the pinned left endpoint has exact squared error
`Dₚ(2 i)` on the full stationary Wilson path. -/
theorem integral_slab_anchor_residual (P : PrincipalEigenpair S β) (n : ℕ)
    (i : Fin (n + 1)) (f : Obs) :
    (∫ p, (f (p i) - ((doobMarkovOp P)^[i.val] f) (p 0)) ^ 2 ∂slabPathMeasure P n) =
      doobDissip P (2 * i.val) f := by
  let μ := slabPathMeasure P n
  let F := (doobMarkovOp P)^[i.val] f
  have hi (j : Fin (n + 1)) (h : Obs) : MemLp (fun p : Fin (n + 1) → Cfg => h (p j)) 2 μ := by
    obtain ⟨C, hC⟩ := h.bounded'
    exact MemLp.of_bound (h.measurable'.comp (measurable_pi_apply j)).aestronglyMeasurable
      C (Eventually.of_forall fun p => by
        change ‖h.toFun (p j)‖ ≤ C
        rw [Real.norm_eq_abs]
        exact hC (p j))
  have h1 := (hi i f).integrable_sq
  have h2 := (hi 0 F).integrable_sq
  have hx : Integrable (fun p => F (p 0) * f (p i)) μ :=
    (hi 0 F).integrable_mul (hi i f)
  have h3 : Integrable (fun p => 2 * (F (p 0) * f (p i))) μ := hx.const_mul 2
  have hinner := (doobDissip_even_eq_sub_l2NormSq P i.val f).symm
  change (∫ p, (f (p i) - F (p 0)) ^ 2 ∂μ) = _
  have hsq : (fun p : Fin (n + 1) → Cfg => (f (p i) - F (p 0)) ^ 2) =
      fun p => ((f (p i)) ^ 2 - 2 * (F (p 0) * f (p i))) + (F (p 0)) ^ 2 := by
    funext p
    ring
  rw [hsq, integral_add (f := fun p => (f (p i)) ^ 2 - 2 * (F (p 0) * f (p i)))
    (h1.sub h3) h2, integral_sub h1 h3, integral_const_mul]
  have hcross : (∫ p, F (p 0) * f (p i) ∂μ) = ∫ U, (F U) ^ 2 ∂groundStateMeasure P := by
    rw [integral_slab_anchor_slice P n i F f]; simp [F, pow_two]
  have hleft : (∫ p, (F (p 0)) ^ 2 ∂μ) = ∫ U, (F U) ^ 2 ∂groundStateMeasure P := by
    rw [← slabPathMeasure_map_zero P n,
      integral_map (measurable_pi_apply 0).aemeasurable (F.measurable'.pow_const 2).aestronglyMeasurable]
  have hmid : (∫ p, (f (p i)) ^ 2 ∂μ) = ∫ U, (f U) ^ 2 ∂groundStateMeasure P := by
    have hh := integral_slab_anchor_slice P n i (constObs S 1) (f * f)
    have hsa := doobMarkovOp_pow_selfAdjoint P i.val (constObs S 1) (f * f)
    rw [doobMarkovOp_pow_const] at hsa
    unfold l2Inner at hsa
    change (∫ U, (1 : ℝ) * ((doobMarkovOp P)^[i.val] (f * f)) U ∂groundStateMeasure P) =
      ∫ U, (1 : ℝ) * (f * f) U ∂groundStateMeasure P at hsa
    change (∫ p, (1 : ℝ) * (f (p i) * f (p i)) ∂μ) =
      ∫ U, (1 : ℝ) * ((doobMarkovOp P)^[i.val] (f * f)) U ∂groundStateMeasure P at hh
    rw [hsa] at hh
    change (∫ p, (1 : ℝ) * (f (p i) * f (p i)) ∂μ) =
      ∫ U, (1 : ℝ) * (f U * f U) ∂groundStateMeasure P at hh
    simpa only [one_mul, pow_two] using hh
  rw [hleft, hmid, hcross]
  unfold l2NormSq at hinner
  linarith

private lemma slab_norm_sub_expand (μ : Measure Cfg) [IsFiniteMeasure μ] (f g : Obs) :
    l2NormSq μ (f - g) = l2NormSq μ f + l2NormSq μ g - 2 * l2Inner μ f g := by
  rw [← PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq, l2Inner_sub_left,
    l2Inner_sub_right, l2Inner_sub_right, l2Inner_comm μ g f,
    PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq,
    PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  ring

/-- The loss from predicting through `k` steps is bounded by twice the
lag-`k` dissipation, including for a reversible transfer with negative spectrum. -/
theorem doobDissip_even_le_two (P : PrincipalEigenpair S β) (k : ℕ) (f : Obs) :
    doobDissip P (2 * k) f ≤ 2 * doobDissip P k f := by
  let ν := groundStateMeasure P
  let g := (doobMarkovOp P)^[k] f
  have h := doobDissip_even_eq_sub_l2NormSq P k f
  have hnonneg := l2NormSq_nonneg ν (f - g)
  rw [slab_norm_sub_expand] at hnonneg
  have hd : doobDissip P k f = l2NormSq ν f - l2Inner ν f g := by
    unfold doobDissip
    rw [l2Inner_sub_right, PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  change doobDissip P (2 * k) f = l2NormSq ν f - l2NormSq ν g at h
  linarith only [h, hd, hnonneg]

/-- On a full stationary Wilson slab, every refinement of the pinned data
shares a single budget with the residual left after refinement. The base
data may include both farther anchors and the literal polar field. The added
data can be all frozen guards and the complete scattered-failure readout. -/
theorem slab_guard_failure_reveal_budget (P : PrincipalEigenpair S β) (n : ℕ)
    (i j : Fin (n + 1)) (f : Obs)
    {base reveal : MeasurableSpace (Fin (n + 1) → Cfg)}
    (hbr : base ≤ reveal) (hr : reveal ≤ (MeasurableSpace.pi : MeasurableSpace (Fin (n + 1) → Cfg)))
    (hpin : Measurable[base] (fun p : Fin (n + 1) → Cfg => p 0)) :
    let μ := slabPathMeasure P n
    let F := fun p : Fin (n + 1) → Cfg => (f (p i) + f (p j)) / 2
    (∫ p, (μ[F | reveal] p - μ[F | base] p) ^ 2 ∂μ) +
      (∫ p, (F p - μ[F | reveal] p) ^ 2 ∂μ) ≤
        (doobDissip P (2 * i.val) f + doobDissip P (2 * j.val) f) / 2 := by
  let μ := slabPathMeasure P n
  let F := fun p : Fin (n + 1) → Cfg => (f (p i) + f (p j)) / 2
  let g := (doobMarkovOp P)^[i.val] f
  let h := (doobMarkovOp P)^[j.val] f
  let A := fun p : Fin (n + 1) → Cfg => (g (p 0) + h (p 0)) / 2
  have hp (l : Fin (n + 1)) (v : Obs) : MemLp (fun p => v (p l)) 2 μ := by
    obtain ⟨C, hC⟩ := v.bounded'
    exact MemLp.of_bound (v.measurable'.comp (measurable_pi_apply l)).aestronglyMeasurable C
      (Eventually.of_forall fun p => by
        change ‖v.toFun (p l)‖ ≤ C
        rw [Real.norm_eq_abs]
        exact hC (p l))
  have hF : MemLp F 2 μ := by
    simpa only [F, Pi.add_apply, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)] using
      ((hp i f).add (hp j f)).const_mul ((2 : ℝ)⁻¹)
  have hA : MemLp A 2 μ := by
    simpa only [A, Pi.add_apply, div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹)] using
      ((hp 0 g).add (hp 0 h)).const_mul ((2 : ℝ)⁻¹)
  have hAm : StronglyMeasurable[base] A :=
    (((g.measurable'.comp hpin).add (h.measurable'.comp hpin)).div_const 2).stronglyMeasurable
  have hb : base ≤ (MeasurableSpace.pi : MeasurableSpace (Fin (n + 1) → Cfg)) :=
    hbr.trans hr
  have hBase := integral_sq_sub_eq_condVar_add (μ := μ) hb hF hA hAm
  unfold condVar at hBase
  rw [integral_condExp hb] at hBase
  simp only [Pi.pow_apply, Pi.sub_apply] at hBase
  have hSplit := threeLevel_condExp_pythagoras (μ := μ) hbr hr le_rfl hF
  have htop : μ[F | (MeasurableSpace.pi : MeasurableSpace (Fin (n + 1) → Cfg))] = F :=
    condExp_of_stronglyMeasurable le_rfl
      (((f.measurable'.comp (measurable_pi_apply i)).add
        (f.measurable'.comp (measurable_pi_apply j))).div_const 2).stronglyMeasurable
      (hF.integrable one_le_two)
  rw [htop] at hSplit
  have hi : Integrable (fun p => (f (p i) - g (p 0)) ^ 2) μ :=
    ((hp i f).sub (hp 0 g)).integrable_sq
  have hj : Integrable (fun p => (f (p j) - h (p 0)) ^ 2) μ :=
    ((hp j f).sub (hp 0 h)).integrable_sq
  have hAnchor : (∫ p, (F p - A p) ^ 2 ∂μ) ≤
      ((∫ p, (f (p i) - g (p 0)) ^ 2 ∂μ) +
        (∫ p, (f (p j) - h (p 0)) ^ 2 ∂μ)) / 2 := by
    rw [← integral_add hi hj, div_eq_mul_inv, ← integral_mul_const]
    apply integral_mono (hF.sub hA).integrable_sq ((hi.add hj).mul_const _)
    intro p
    dsimp [F, A]
    nlinarith [sq_nonneg ((f (p i) - g (p 0)) - (f (p j) - h (p 0)))]
  have hnonneg : 0 ≤ ∫ p, (μ[F | base] p - A p) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hI := integral_slab_anchor_residual P n i f
  have hJ := integral_slab_anchor_residual P n j f
  change (∫ p, (f (p i) - g (p 0)) ^ 2 ∂μ) = _ at hI
  change (∫ p, (f (p j) - h (p 0)) ^ 2 ∂μ) = _ at hJ
  rw [hI, hJ] at hAnchor
  dsimp only
  linarith only [hBase, hSplit, hAnchor, hnonneg]

/-- A single lag bound for the relative predictor gain and retained residual
when both tested slices lie within `k` steps of the pinned left anchor. -/
theorem slab_guard_failure_reveal_physical_budget (P : PrincipalEigenpair S β) (n k : ℕ)
    (i j : Fin (n + 1)) (hi : i.val ≤ k) (hj : j.val ≤ k) (f : Obs)
    {base reveal : MeasurableSpace (Fin (n + 1) → Cfg)}
    (hbr : base ≤ reveal) (hr : reveal ≤ (MeasurableSpace.pi : MeasurableSpace (Fin (n + 1) → Cfg)))
    (hpin : Measurable[base] (fun p : Fin (n + 1) → Cfg => p 0)) :
    let μ := slabPathMeasure P n
    let F := fun p : Fin (n + 1) → Cfg => (f (p i) + f (p j)) / 2
    (∫ p, (μ[F | reveal] p - μ[F | base] p) ^ 2 ∂μ) +
      (∫ p, (F p - μ[F | reveal] p) ^ 2 ∂μ) ≤ 2 * doobDissip P k f := by
  refine (slab_guard_failure_reveal_budget P n i j f hbr hr hpin).trans ?_
  have hI := doobDissip_two_mul_mono P f hi
  have hJ := doobDissip_two_mul_mono P f hj
  linarith only [hI, hJ, doobDissip_even_le_two P k f]

/-- The actual two-slice polar map, with both complete end slices retained.
The added sigma-field may be generated by any measurable guard and
censored patch readout on the slab. -/
theorem slab_literal_polar_guard_failure_budget {b : ℕ} [NeZero b] {β : ℝ}
    (P : PrincipalEigenpair (spatialTorus3D (2 * b)) β) (n k : ℕ)
    (i j : Fin (n + 1)) (hi : i.val ≤ k) (hj : j.val ≤ k)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (2 * b))))
    {extra : MeasurableSpace (Fin (n + 1) → SpatialConfig (spatialTorus3D (2 * b)))}
    (he : extra ≤ MeasurableSpace.pi) :
    let base := MeasurableSpace.comap
      (fun p : Fin (n + 1) → SpatialConfig (spatialTorus3D (2 * b)) =>
        (p 0, p (Fin.last n), slabBlockStep b (p i, p j))) inferInstance
    let reveal := base ⊔ extra
    let μ := slabPathMeasure P n
    let F := fun p : Fin (n + 1) → SpatialConfig (spatialTorus3D (2 * b)) =>
      (f (p i) + f (p j)) / 2
    (∫ p, (μ[F | reveal] p - μ[F | base] p) ^ 2 ∂μ) ≤ 2 * doobDissip P k f := by
  dsimp only
  have htag : Measurable[MeasurableSpace.pi]
      (fun p : Fin (n + 1) → SpatialConfig (spatialTorus3D (2 * b)) =>
        (p 0, p (Fin.last n), slabBlockStep b (p i, p j))) :=
    (measurable_pi_apply 0).prodMk
      ((measurable_pi_apply (Fin.last n)).prodMk
        ((measurable_slabBlockStep b).comp
          ((measurable_pi_apply i).prodMk (measurable_pi_apply j))))
  have hpin : Measurable[MeasurableSpace.comap
      (fun p : Fin (n + 1) → SpatialConfig (spatialTorus3D (2 * b)) =>
        (p 0, p (Fin.last n), slabBlockStep b (p i, p j))) inferInstance] (fun p => p 0) :=
    measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)
  have h := slab_guard_failure_reveal_physical_budget P n k i j hi hj f
    le_sup_left (sup_le htag.comap_le he) hpin
  dsimp only at h
  exact (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans h

#print axioms slab_guard_failure_reveal_budget
#print axioms slab_guard_failure_reveal_physical_budget
#print axioms slab_literal_polar_guard_failure_budget

/-- Compare an anchor-preserving stationary path update with the Wilson
transfer. The explicit residual cross term gives a constant-one upper bound
for positive leaf updates. The factor-two bound applies to every
stationary coupling preserving the left anchor. -/
theorem slab_anchored_update_comparison (P : PrincipalEigenpair S β) (n : ℕ)
    (i : Fin (n + 1)) (f : Obs)
    (γ : Measure ((Fin (n + 1) → Cfg) × (Fin (n + 1) → Cfg)))
    (hfst : γ.map Prod.fst = slabPathMeasure P n)
    (hsnd : γ.map Prod.snd = slabPathMeasure P n)
    (hanchor : ∀ᵐ q ∂γ, q.1 0 = q.2 0) :
    let R := fun p : Fin (n + 1) → Cfg => f (p i) - ((doobMarkovOp P)^[i.val] f) (p 0)
    let D := (1 / 2 : ℝ) * ∫ q, (f (q.1 i) - f (q.2 i)) ^ 2 ∂γ
    D = doobDissip P (2 * i.val) f - (∫ q, R q.1 * R q.2 ∂γ) ∧
      D ≤ 2 * doobDissip P (2 * i.val) f := by
  dsimp only
  let μ := slabPathMeasure P n
  let F := (doobMarkovOp P)^[i.val] f
  let R := fun p : Fin (n + 1) → Cfg => f (p i) - F (p 0)
  have hRmeas : Measurable R := (f.measurable'.comp (measurable_pi_apply i)).sub
    (F.measurable'.comp (measurable_pi_apply 0))
  have hR : MemLp R 2 μ := by
    obtain ⟨C, hC⟩ := f.bounded'
    obtain ⟨B, hB⟩ := F.bounded'
    refine MemLp.of_bound hRmeas.aestronglyMeasurable (C + B) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hC _) (hB _))
  have hl : MemLp (fun q => R q.1) 2 γ := by
    exact (show MemLp R 2 (γ.map Prod.fst) by rw [hfst]; exact hR).comp_of_map
      measurable_fst.aemeasurable
  have hr : MemLp (fun q => R q.2) 2 γ := by
    exact (show MemLp R 2 (γ.map Prod.snd) by rw [hsnd]; exact hR).comp_of_map
      measurable_snd.aemeasurable
  have hleft : (∫ q, (R q.1) ^ 2 ∂γ) = doobDissip P (2 * i.val) f := by
    rw [← integral_map measurable_fst.aemeasurable (hRmeas.pow_const 2).aestronglyMeasurable, hfst]
    exact integral_slab_anchor_residual P n i f
  have hright : (∫ q, (R q.2) ^ 2 ∂γ) = doobDissip P (2 * i.val) f := by
    rw [← integral_map measurable_snd.aemeasurable (hRmeas.pow_const 2).aestronglyMeasurable, hsnd]
    exact integral_slab_anchor_residual P n i f
  have hdiff : (∫ q, (f (q.1 i) - f (q.2 i)) ^ 2 ∂γ) =
      ∫ q, ((R q.1) ^ 2 + (R q.2) ^ 2) - 2 * (R q.1 * R q.2) ∂γ := by
    apply integral_congr_ae
    filter_upwards [hanchor] with q hq
    change _ = ((f (q.1 i) - F (q.1 0)) ^ 2 + (f (q.2 i) - F (q.2 0)) ^ 2) -
      2 * ((f (q.1 i) - F (q.1 0)) * (f (q.2 i) - F (q.2 0)))
    rw [hq]
    ring
  change (1 / 2 : ℝ) * _ = doobDissip P (2 * i.val) f - (∫ q, R q.1 * R q.2 ∂γ) ∧ _
  have hsum : Integrable (fun q => (R q.1) ^ 2 + (R q.2) ^ 2) γ :=
    hl.integrable_sq.add hr.integrable_sq
  have hcross : Integrable (fun q => 2 * (R q.1 * R q.2)) γ :=
    (hl.integrable_mul hr).const_mul 2
  rw [hdiff, integral_sub hsum hcross, integral_add hl.integrable_sq hr.integrable_sq,
    integral_const_mul, hleft, hright]
  constructor
  · ring
  · have hn : 0 ≤ ∫ q, ((R q.1) ^ 2 + (R q.2) ^ 2) + 2 * (R q.1 * R q.2) ∂γ := by
      apply integral_nonneg
      intro q
      change 0 ≤ ((R q.1) ^ 2 + (R q.2) ^ 2) + 2 * (R q.1 * R q.2)
      nlinarith [sq_nonneg (R q.1 + R q.2)]
    rw [integral_add hsum hcross, integral_add hl.integrable_sq hr.integrable_sq,
      integral_const_mul, hleft, hright] at hn
    linarith

/-- On the actual Wilson slab, a conditional heat-bath update on any
refinement of the left anchor pays the pinned residual less the gain
from the additional observations. -/
theorem slab_anchored_conditional_variance_eq (P : PrincipalEigenpair S β) (n : ℕ)
    (i : Fin (n + 1)) (f : Obs) {m : MeasurableSpace (Fin (n + 1) → Cfg)}
    (hm : m ≤ (MeasurableSpace.pi : MeasurableSpace (Fin (n + 1) → Cfg)))
    (hanchor : Measurable[m] (fun p : Fin (n + 1) → Cfg => p 0)) :
    let μ := slabPathMeasure P n
    doobDissip P (2 * i.val) f =
      (∫ p, Var[(fun p => f (p i)); μ | m] p ∂μ) +
      ∫ p, (μ[(fun q => f (q i)) | m] p - ((doobMarkovOp P)^[i.val] f) (p 0)) ^ 2 ∂μ := by
  let μ := slabPathMeasure P n
  let F := (doobMarkovOp P)^[i.val] f
  have hmark (j : Fin (n + 1)) (h : Obs) : MemLp (fun p : Fin (n + 1) → Cfg => h (p j)) 2 μ := by
    obtain ⟨C, hC⟩ := h.bounded'
    exact MemLp.of_bound (h.measurable'.comp (measurable_pi_apply j)).aestronglyMeasurable C
      (Eventually.of_forall fun p => by
        change ‖h.toFun (p j)‖ ≤ C
        rw [Real.norm_eq_abs]
        exact hC (p j))
  have hp : StronglyMeasurable[m] (fun p : Fin (n + 1) → Cfg => F (p 0)) :=
    (F.measurable'.comp hanchor).stronglyMeasurable
  rw [← integral_slab_anchor_residual P n i f]
  exact integral_sq_sub_eq_condVar_add (μ := μ) hm (hmark i f) (hmark 0 F) hp

/-- The stationary Wilson prediction budget grows at most linearly in
the time separation, even for a test spread over many transfer modes. -/
theorem doob_even_dissip_le_linear (P : PrincipalEigenpair S β) (i : ℕ) (f : Obs) :
    doobDissip P (2 * i) f ≤ 2 * (i : ℝ) * doobDissip P 1 f := by
  let μ := groundStateMeasure P
  let Q := doobMarkovOp P
  have hdrop (u : Obs) : doobDissip P 2 (Q u) ≤ doobDissip P 2 u := by
    have h := l2NormSq_nonneg μ (u - Q (Q u))
    rw [slab_norm_sub_expand μ u (Q (Q u))] at h
    change 0 ≤ l2NormSq μ u + l2NormSq μ (Q (Q u)) -
      2 * l2Inner μ u (doobMarkovOp P (Q u)) at h
    rw [doobMarkovOp_selfAdjoint, PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq] at h
    have e₁ := doobDissip_even_eq_sub_l2NormSq P 1 (Q u)
    have e₂ := doobDissip_even_eq_sub_l2NormSq P 1 u
    change doobDissip P 2 (Q u) = l2NormSq μ (Q u) - l2NormSq μ (Q (Q u)) at e₁
    change doobDissip P 2 u = l2NormSq μ u - l2NormSq μ (Q u) at e₂
    linarith
  have hpow (j : ℕ) : doobDissip P 2 (Q^[j] f) ≤ doobDissip P 2 f := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact (hdrop _).trans ih
  have hstep : doobDissip P 2 f ≤ 2 * doobDissip P 1 f := doobDissip_even_le_two P 1 f
  have hlinear : doobDissip P (2 * i) f ≤ (i : ℝ) * doobDissip P 2 f := by
    induction i with
    | zero =>
      simpa only [Nat.mul_zero, Nat.cast_zero, zero_mul, doobDissip_zero] using
        (le_rfl : (0 : ℝ) ≤ 0)
    | succ j ih =>
      have hnow := doobDissip_even_eq_sub_l2NormSq P (j + 1) f
      rw [Function.iterate_succ_apply'] at hnow
      have hprev := doobDissip_even_eq_sub_l2NormSq P j f
      have hp := doobDissip_even_eq_sub_l2NormSq P 1 (Q^[j] f)
      change doobDissip P (2 * (j + 1)) f =
        l2NormSq μ f - l2NormSq μ (Q (Q^[j] f)) at hnow
      change doobDissip P (2 * j) f = l2NormSq μ f - l2NormSq μ (Q^[j] f) at hprev
      change doobDissip P 2 (Q^[j] f) =
        l2NormSq μ (Q^[j] f) - l2NormSq μ (Q (Q^[j] f)) at hp
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [hpow j]
  exact hlinear.trans (by
    rw [mul_comm (2 : ℝ) (i : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg i))

/-- In the six-slice released-anchor slab the two central slices are at
lags two and three from the left pin. All guard and failure information
shares the resulting five-unit microscopic budget with the retained residual. -/
theorem sixSlice_guard_failure_reveal_budget (P : PrincipalEigenpair S β) (f : Obs)
    {base reveal : MeasurableSpace (Fin 6 → Cfg)}
    (hbr : base ≤ reveal) (hr : reveal ≤ (MeasurableSpace.pi : MeasurableSpace (Fin 6 → Cfg)))
    (hpin : Measurable[base] (fun p : Fin 6 → Cfg => p 0)) :
    let μ := slabPathMeasure P 5
    let F := fun p : Fin 6 → Cfg => (f (p 2) + f (p 3)) / 2
    (∫ p, (μ[F | reveal] p - μ[F | base] p) ^ 2 ∂μ) +
      (∫ p, (F p - μ[F | reveal] p) ^ 2 ∂μ) ≤ 5 * doobDissip P 1 f := by
  refine (slab_guard_failure_reveal_budget P 5 2 3 f hbr hr hpin).trans ?_
  have h₂ := doob_even_dissip_le_linear P 2 f
  have h₃ := doob_even_dissip_le_linear P 3 f
  norm_num at h₂ h₃ ⊢
  linarith only [h₂, h₃]

#print axioms sixSlice_guard_failure_reveal_budget

/-- For a translated stationary slice mark, the prediction budget is the
first difference of its actual stationary transfer correlations. Both powers
come from the same Wilson principal eigenpair. -/
theorem doob_translated_even_dissip_eq_first_diff (P : PrincipalEigenpair S β)
    (j i : ℕ) (f : Obs) :
    doobDissip P (2 * i) ((doobMarkovOp P)^[j] f) =
      l2Inner (groundStateMeasure P) f ((doobMarkovOp P)^[2 * j] f) -
      l2Inner (groundStateMeasure P) f ((doobMarkovOp P)^[2 * (j + i)] f) := by
  have hpair (k : ℕ) : l2Inner (groundStateMeasure P) f ((doobMarkovOp P)^[2 * k] f) =
      l2NormSq (groundStateMeasure P) ((doobMarkovOp P)^[k] f) := by
    rw [two_mul, Function.iterate_add_apply, doobMarkovOp_pow_selfAdjoint,
      PhysicalWilsonTransferOperator.l2Inner_self_eq_l2NormSq]
  rw [doobDissip_even_eq_sub_l2NormSq, hpair j, hpair (j + i),
    Nat.add_comm j i, Function.iterate_add_apply]

/-- Revealing any finite sequence of nested cell observations on the
actual Wilson slab spends one common temporal budget. The estimate
charges the martingale increments without a factor for the cell count. -/
theorem slab_anchored_filtration_energy_le (P : PrincipalEigenpair S β) (n : ℕ)
    (i : Fin (n + 1)) (f : Obs) {N : ℕ}
    (m : Fin (N + 1) → MeasurableSpace (Fin (n + 1) → Cfg))
    (hm : ∀ j, m j ≤ (MeasurableSpace.pi : MeasurableSpace (Fin (n + 1) → Cfg)))
    (hmono : Monotone m)
    (hanchor : Measurable[m 0] (fun p : Fin (n + 1) → Cfg => p 0)) :
    let μ := slabPathMeasure P n
    let X := fun p : Fin (n + 1) → Cfg => f (p i)
    (∑ j : Fin N, ∫ p, (μ[X | m j.succ] p - μ[X | m j.castSucc] p) ^ 2 ∂μ) ≤
      2 * (i.val : ℝ) * doobDissip P 1 f := by
  let μ := slabPathMeasure P n
  let X := fun p : Fin (n + 1) → Cfg => f (p i)
  have hX : MemLp X 2 μ := by
    obtain ⟨C, hC⟩ := f.bounded'
    exact MemLp.of_bound (f.measurable'.comp (measurable_pi_apply i)).aestronglyMeasurable
      C (Eventually.of_forall fun p => by
        change ‖f.toFun (p i)‖ ≤ C
        rw [Real.norm_eq_abs]
        exact hC (p i))
  have hmart := increasing_condExp_pythagoras (μ := μ) m hm
    (fun j => hmono (Fin.castSucc_le_succ j)) hX
  have hc : MemLp (μ[X | m 0]) 2 μ := hX.condExp one_le_two
  have hcm : StronglyMeasurable[m (Fin.last N)] (μ[X | m 0]) :=
    stronglyMeasurable_condExp.mono (hmono (Fin.zero_le _))
  have hpyth := integral_sq_sub_eq_condVar_add (μ := μ) (hm (Fin.last N)) hX hc hcm
  have hvar : (∫ p, Var[X; μ | m 0] p ∂μ) = ∫ p, (X p - μ[X | m 0] p) ^ 2 ∂μ := by
    unfold condVar
    rw [integral_condExp (hm 0)]
    rfl
  rw [← hvar, hmart] at hpyth
  have ha := slab_anchored_conditional_variance_eq P n i f (hm 0) hanchor
  let F := (doobMarkovOp P)^[i.val] f
  have hb : 0 ≤ ∫ p, (μ[X | m 0] p - F (p 0)) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hlast : 0 ≤ ∫ p, Var[X; μ | m (Fin.last N)] p ∂μ := by
    unfold condVar
    rw [integral_condExp (hm (Fin.last N))]
    exact integral_nonneg fun _ => sq_nonneg _
  change (∑ j : Fin N, ∫ p, (μ[X | m j.succ] p - μ[X | m j.castSucc] p) ^ 2 ∂μ) ≤ _
  change doobDissip P (2 * i.val) f =
    (∫ p, Var[X; μ | m 0] p ∂μ) + (∫ p, (μ[X | m 0] p - F (p 0)) ^ 2 ∂μ) at ha
  linarith [doob_even_dissip_le_linear P i.val f]

#print axioms integral_slab_anchor_slice
#print axioms integral_slab_anchor_residual
#print axioms slab_anchored_update_comparison
#print axioms slab_anchored_conditional_variance_eq
#print axioms doob_even_dissip_le_linear
#print axioms doob_translated_even_dissip_eq_first_diff
#print axioms slab_anchored_filtration_energy_le

end

end AnchoredSlab

end MathIR.YM.SU2ProjectedWilsonMoves
