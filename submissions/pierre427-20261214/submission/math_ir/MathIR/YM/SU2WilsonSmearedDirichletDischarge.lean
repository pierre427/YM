import MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet

/-!
  MathIR/YM/SU2WilsonSmearedDirichletDischarge.lean
  -------------------------------------------------
  Toolchain: Lean 4.32.0 + targeted Mathlib submodules (zero `sorry`, standard axioms only).

  Phase 3 premise discharge for `SU2WilsonSmearedPlaquetteDirichlet`:

  1. **Unconditional discharge of `hNonzero` (`smearedSpatialPlaqVec ≠ 0`)**
     (`smearedSpatialPlaqVec_ne_zero_of_spatialTorus3D`):
     On any 3D spatial torus `spatialTorus3D M` (`2 ≤ M`), for EVERY coupling `β : ℝ`,
     EVERY `PrincipalEigenpair (spatialTorus3D M) β`, EVERY smearing weight `0 ≤ α < 1 / 5`,
     and EVERY iteration count `n : ℕ` (including `n = Nat.floor (r₀ / a k) ^ 2`):
     - Both the identity configuration `U_id ≡ 1` and the single-edge `-1` configuration
       `U_neg` are exact fixed points of `apeSmearStep S α` with strictly positive quaternion
       norm on every edge, so `apeSmear S α n` is continuous at both `U_id` and `U_neg` with
       `smearedSpatialPlaqSumObs S α n U_neg ≤ |P| - 2 < |P| = smearedSpatialPlaqSumObs S α n U_id`.
     - Since `sliceHaar S` is an `IsOpenPosMeasure` and `E.ψ0 > 0` everywhere, any observable
       continuous at two separating points has strictly positive ground-state variance, hence
       `smearedSpatialPlaqVec (spatialTorus3D M) E α n ≠ 0` unconditionally!

  2. **Exact two-slice Dirichlet form identity & temporal-plaquette action upper bound:**
     - `oneStepDirichletEnergy_eq_half_twoSlice_sq`: for ANY gauge-invariant observable `f`
       and `v = centeredMark S E f hf`,
         `oneStepDirichletEnergy S E v =
            (1 / 2) * ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ`.
     - `quatDiffSq_eq_two_mul_temporalDefect`: exact `S³` identity
         `sqNorm4 (q(U) - q(V)) = 2 * (1 - halfReTr (U * V⁻¹))`.
     - `oneStepDirichletEnergy_le_of_lip_temporalDefect`: any `L_f`-link-Lipschitz observable
       (`(f U₀ - f U₁) ^ 2 ≤ L_f ^ 2 * ∑ e, sqNorm4 (q(U₀ e) - q(U₁ e))`) satisfies
         `oneStepDirichletEnergy S E v ≤ L_f ^ 2 * twoSliceExpectedTemporalDefect S E`.

  3. **Reduced continuum consumer (`wilson_smeared_plaquette_temporalDefect_to_continuum_decay`):**
     Eliminates `hNonzero` completely on `spatialTorus3D (M k)` (`2 ≤ M k`, `0 ≤ α < 1/5`)
     and reduces the `O(a)` Dirichlet energy premise to the explicit link-Lipschitz /
     temporal-plaquette action bound.

  `what_it_does_not_establish`:
  - Does NOT prove the weak-coupling link-Lipschitz / temporal-plaquette action bound
    `L_k ^ 2 * twoSliceExpectedTemporalDefect (S k) (E k) ≤ K * a k * corr (S k) (E k) v 0`
    along `β(a) → ∞` (which requires UV control of the interacting `n`-step APE smearing
    sensitivity and variance at physical radius `r₀`).
-/

set_option autoImplicit false

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Filter Topology MeasureTheory
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.ContinuumSchwingerLimitAndMassGap
open MathIR.YM.SU2WilsonKLSusceptibility (centeredMark centeredMark_orth corr corr_zero)
open MathIR.YM.SU2WilsonCofinalContinuum
open MathIR.YM.SU2WilsonSlabSurvivalToContinuum
open MathIR.YM.SU2WilsonSmearedPlaquetteDirichlet
open MathIR.Bridge.CompactGroupOSInstantiation

namespace MathIR.YM.SU2WilsonSmearedDirichletDischarge

/-! ## 1. Unconditional non-degeneracy (`hNonzero` discharge) -/

/-- The central element `-I ∈ SU(2)`. -/
def negOneSU2 : SU2Mat :=
  s3ToSU2 ⟨![-1, 0, 0, 0], by simp [sqNorm4]⟩

private theorem su2Mat_ext' {A B : SU2Mat} (h : A.val = B.val) : A = B := by
  cases A; cases B; simp only at h; subst h; rfl

theorem negOneSU2_val : negOneSU2.val = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [negOneSU2, s3ToSU2, Complex.ext_iff]

theorem negOneSU2_inv : negOneSU2⁻¹ = negOneSU2 := by
  have hmul : negOneSU2 * negOneSU2 = 1 := by
    apply su2Mat_ext'
    change negOneSU2.val * negOneSU2.val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [negOneSU2_val, neg_mul_neg, one_mul]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

theorem halfReTr_one : halfReTr (1 : SU2Mat) = 1 := by
  unfold halfReTr
  change (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = 1
  simp

theorem halfReTr_negOneSU2 : halfReTr negOneSU2 = -1 := by
  unfold halfReTr
  rw [negOneSU2_val, Matrix.trace_fin_two]
  norm_num

/-- A configuration `U` is central `±I`-valued if every link is `1` or `negOneSU2`. -/
def IsCentralPM (S : SpatialSlice) (U : SpatialConfig S) : Prop :=
  ∀ e : S.Edge, U e = 1 ∨ U e = negOneSU2

private theorem mul_central_val {A B : SU2Mat} (hA : A = 1 ∨ A = negOneSU2)
    (hB : B = 1 ∨ B = negOneSU2) :
    A * B = 1 ∨ A * B = negOneSU2 := by
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · left; simp
  · right; simp
  · right; simp
  · left
    apply su2Mat_ext'
    change negOneSU2.val * negOneSU2.val = (1 : Matrix (Fin 2) (Fin 2) ℂ)
    rw [negOneSU2_val, neg_mul_neg, one_mul]

private theorem inv_central_val {A : SU2Mat} (hA : A = 1 ∨ A = negOneSU2) :
    A⁻¹ = 1 ∨ A⁻¹ = negOneSU2 := by
  rcases hA with rfl | rfl
  · left; simp
  · right; exact negOneSU2_inv

private theorem central_val_eq_smul {A : SU2Mat} (hA : A = 1 ∨ A = negOneSU2) :
    ∃ s : ℝ, |s| = 1 ∧ A.val = (s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases hA with rfl | rfl
  · refine ⟨1, by norm_num, ?_⟩
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    simp
  · refine ⟨-1, by norm_num, ?_⟩
    rw [negOneSU2_val]
    simp

private theorem projSU2_smul_one_pos {c : ℝ} (hc : 0 < c) (fb : SU2Mat) :
    projSU2 ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) fb = 1 := by
  have hQ : IsQuatMat ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    isQuatMat_smul_real c (isQuatMat_of_su2 1)
  have hnorm : quatNormSq ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ 2 := by
    unfold quatNormSq sqNorm4 quatCoords
    simp
  have hpos : 0 < quatNormSq ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hnorm]; positivity
  apply su2Mat_ext'
  rw [projSU2_val_of_pos hQ hpos, hnorm, Real.sqrt_sq hc.le, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'), one_smul]
  rfl

private theorem projSU2_smul_one_neg {c : ℝ} (hc : c < 0) (fb : SU2Mat) :
    projSU2 ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) fb = negOneSU2 := by
  have hQ : IsQuatMat ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    isQuatMat_smul_real c (isQuatMat_of_su2 1)
  have hnorm : quatNormSq ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = c ^ 2 := by
    unfold quatNormSq sqNorm4 quatCoords
    simp
  have hpos : 0 < quatNormSq ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [hnorm]; exact sq_pos_of_ne_zero hc.ne
  apply su2Mat_ext'
  rw [projSU2_val_of_pos hQ hpos, hnorm, Real.sqrt_sq_eq_abs, abs_of_neg hc, smul_smul,
    negOneSU2_val]
  have hmul : (((-c : ℝ) : ℂ)⁻¹ * (c : ℂ)) = -1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have : (-c)⁻¹ * c = -1 := by field_simp [hc.ne]
    exact_mod_cast this
  rw [hmul, neg_one_smul]

/-- Continuity of `projSU2 (M ·) (fb ·)` at any point `x` where `0 < quatNormSq (M x)`. -/
theorem continuousAt_projSU2_of_pos {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin 2) (Fin 2) ℂ} {fb : X → SU2Mat} {x : X}
    (hM : ContinuousAt M x) (hpos : 0 < quatNormSq (M x)) :
    ContinuousAt (fun y => projSU2 (M y) (fb y)) x := by
  have hnorm_cont : ContinuousAt (fun y => quatNormSq (M y)) x :=
    continuous_quatNormSq.continuousAt.comp hM
  have hcoords_cont : ContinuousAt (fun y => quatCoords (M y)) x :=
    continuous_quatCoords.continuousAt.comp hM
  have hopen : ∀ᶠ y in 𝓝 x, 0 < quatNormSq (M y) :=
    hnorm_cont.eventually (Ioi_mem_nhds hpos)
  let g : X → S3 := fun y =>
    if h : 0 < quatNormSq (M y) then
      ⟨fun i => (Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) i, by
        unfold sqNorm4
        have hr : Real.sqrt (quatNormSq (M y)) ^ 2 = quatNormSq (M y) := Real.sq_sqrt h.le
        have hsum : quatCoords (M y) 0 ^ 2 + quatCoords (M y) 1 ^ 2 +
            quatCoords (M y) 2 ^ 2 + quatCoords (M y) 3 ^ 2 = quatNormSq (M y) := rfl
        have hfactor :
            ((Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) 0) ^ 2 +
              ((Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) 1) ^ 2 +
              ((Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) 2) ^ 2 +
              ((Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) 3) ^ 2 =
            (Real.sqrt (quatNormSq (M y)) ^ 2)⁻¹ *
              (quatCoords (M y) 0 ^ 2 + quatCoords (M y) 1 ^ 2 +
                quatCoords (M y) 2 ^ 2 + quatCoords (M y) 3 ^ 2) := by ring
        rw [hfactor, hsum, hr, inv_mul_cancel₀ h.ne']⟩
    else su2ToS3 1
  have hval_cont : ContinuousAt
      (fun y => fun i : Fin 4 => (Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) i) x := by
    rw [continuousAt_pi]
    intro i
    exact ((Real.continuous_sqrt.continuousAt.comp hnorm_cont).inv₀
      (Real.sqrt_pos.mpr hpos).ne').mul ((continuous_apply i).continuousAt.comp hcoords_cont)
  have hg_cont : ContinuousAt g x := by
    rw [ContinuousAt, tendsto_subtype_rng]
    have hev : (fun y => (g y).1) =ᶠ[𝓝 x]
        (fun y i => (Real.sqrt (quatNormSq (M y)))⁻¹ * quatCoords (M y) i) :=
      hopen.mono fun y hy => by simp [g, hy]
    have hgx : (g x).1 = fun i => (Real.sqrt (quatNormSq (M x)))⁻¹ * quatCoords (M x) i := by
      simp [g, hpos]
    rw [hgx]
    exact hval_cont.tendsto.congr' hev.symm
  have hcomp : ContinuousAt (fun y => su2ToS3Homeomorph.symm (g y)) x :=
    su2ToS3Homeomorph.symm.continuous.continuousAt.comp hg_cont
  have hev2 : (fun y => su2ToS3Homeomorph.symm (g y)) =ᶠ[𝓝 x] (fun y => projSU2 (M y) (fb y)) :=
    hopen.mono fun y hy => by simp only [g, projSU2, dif_pos hy]; rfl
  exact hcomp.congr hev2

private theorem sum_ite_central_le_one {S : SpatialSlice} (f : S.Plaq → S.Edge)
    (hf : Function.Injective f) (e : S.Edge) (w : S.Plaq → SU2Mat)
    (hw : ∀ p, w p = 1 ∨ w p = negOneSU2) :
    ∃ s : ℝ, |s| ≤ 1 ∧
      (∑ p : S.Plaq, if f p = e then (w p).val else 0) =
        (s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  by_cases hex : ∃ p₀ : S.Plaq, f p₀ = e
  · obtain ⟨p₀, hp₀⟩ := hex
    have hsum : (∑ p : S.Plaq, if f p = e then (w p).val else 0) = (w p₀).val := by
      rw [Finset.sum_eq_single p₀]
      · simp [hp₀]
      · intro p _ hne
        rw [if_neg (fun h => hne (hf (h.trans hp₀.symm)))]
      · intro h; exact absurd (Finset.mem_univ p₀) h
    obtain ⟨s, hs, hval⟩ := central_val_eq_smul (hw p₀)
    exact ⟨s, hs.le, hsum.trans hval⟩
  · push Not at hex
    refine ⟨0, by norm_num, ?_⟩
    simp [hex]

/-- If `p0, p1, p2, p3` are injective on `S` and `0 ≤ α < 1/5`, then every central `±I`-valued
configuration `U` is a fixed point of `apeSmearStep S α` at which `apeSmearStep S α` is continuous. -/
theorem apeSmearStep_fixed_and_continuousAt_of_centralPM {S : SpatialSlice}
    (h0 : Function.Injective S.p0) (h1 : Function.Injective S.p1)
    (h2 : Function.Injective S.p2) (h3 : Function.Injective S.p3)
    {α : ℝ} (hα0 : 0 ≤ α) (hα5 : α < 1 / 5)
    {U : SpatialConfig S} (hU : IsCentralPM S U) :
    apeSmearStep S α U = U ∧ ContinuousAt (apeSmearStep S α) U := by
  have hedge : ∀ e : S.Edge,
      apeSmearStep S α U e = U e ∧ 0 < quatNormSq (apeStapleSumMat S α U e) := by
    intro e
    have hsum_split :
        (∑ p : S.Plaq, plaqStapleMat S U e p) =
          (∑ p : S.Plaq, if S.p0 p = e then (U (S.p3 p) * U (S.p2 p) * (U (S.p1 p))⁻¹).val else 0) +
          (∑ p : S.Plaq, if S.p1 p = e then ((U (S.p0 p))⁻¹ * U (S.p3 p) * U (S.p2 p)).val else 0) +
          (∑ p : S.Plaq, if S.p2 p = e then ((U (S.p3 p))⁻¹ * U (S.p0 p) * U (S.p1 p)).val else 0) +
          (∑ p : S.Plaq, if S.p3 p = e then (U (S.p0 p) * U (S.p1 p) * (U (S.p2 p))⁻¹).val else 0) := by
      unfold plaqStapleMat
      simp only [Finset.sum_add_distrib]
    obtain ⟨s0, hs0, hE0⟩ := sum_ite_central_le_one S.p0 h0 e _ (fun p =>
      mul_central_val (mul_central_val (hU _) (hU _)) (inv_central_val (hU _)))
    obtain ⟨s1, hs1, hE1⟩ := sum_ite_central_le_one S.p1 h1 e _ (fun p =>
      mul_central_val (mul_central_val (inv_central_val (hU _)) (hU _)) (hU _))
    obtain ⟨s2, hs2, hE2⟩ := sum_ite_central_le_one S.p2 h2 e _ (fun p =>
      mul_central_val (mul_central_val (inv_central_val (hU _)) (hU _)) (hU _))
    obtain ⟨s3, hs3, hE3⟩ := sum_ite_central_le_one S.p3 h3 e _ (fun p =>
      mul_central_val (mul_central_val (hU _) (hU _)) (inv_central_val (hU _)))
    set s := s0 + s1 + s2 + s3 with hs_def
    have hs_abs : |s| ≤ 4 := by
      have := abs_add_le (s0 + s1 + s2) s3
      have := abs_add_le (s0 + s1) s2
      have := abs_add_le s0 s1
      linarith
    have hstaple : (∑ p : S.Plaq, plaqStapleMat S U e p) =
        (s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [hsum_split, hE0, hE1, hE2, hE3]
      simp only [hs_def, Complex.ofReal_add, add_smul]
    rcases hU e with he1 | heNeg
    · have hM : apeStapleSumMat S α U e =
          (((1 - α + α * s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        unfold apeStapleSumMat
        rw [he1, hstaple]
        change ((1 - α : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (α : ℂ) • ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
        rw [smul_smul, ← add_smul]
        congr 1; push_cast; ring
      have hc : 0 < 1 - α + α * s := by
        have hlo : -4 ≤ s := (abs_le.mp hs_abs).1
        nlinarith
      have hnorm : quatNormSq (apeStapleSumMat S α U e) = (1 - α + α * s) ^ 2 := by
        rw [hM]; unfold quatNormSq sqNorm4 quatCoords; simp
      refine ⟨?_, by rw [hnorm]; exact sq_pos_of_ne_zero hc.ne'⟩
      unfold apeSmearStep
      rw [hM, he1, projSU2_smul_one_pos hc]
    · have hM : apeStapleSumMat S α U e =
          (((-(1 - α) + α * s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
        unfold apeStapleSumMat
        rw [heNeg, negOneSU2_val, hstaple]
        rw [smul_neg, smul_smul, ← neg_smul, ← add_smul]
        congr 1; push_cast; ring
      have hc : -(1 - α) + α * s < 0 := by
        have hhi : s ≤ 4 := (abs_le.mp hs_abs).2
        nlinarith
      have hnorm : quatNormSq (apeStapleSumMat S α U e) = (-(1 - α) + α * s) ^ 2 := by
        rw [hM]; unfold quatNormSq sqNorm4 quatCoords; simp
      refine ⟨?_, by rw [hnorm]; exact sq_pos_of_ne_zero hc.ne⟩
      unfold apeSmearStep
      rw [hM, heNeg, projSU2_smul_one_neg hc]
  refine ⟨funext fun e => (hedge e).1, ?_⟩
  rw [continuousAt_pi]
  intro e
  exact continuousAt_projSU2_of_pos (continuous_apeStapleSumMat S α e).continuousAt (hedge e).2

theorem apeSmear_fixed_and_continuousAt_of_centralPM {S : SpatialSlice}
    (h0 : Function.Injective S.p0) (h1 : Function.Injective S.p1)
    (h2 : Function.Injective S.p2) (h3 : Function.Injective S.p3)
    {α : ℝ} (hα0 : 0 ≤ α) (hα5 : α < 1 / 5)
    {U : SpatialConfig S} (hU : IsCentralPM S U) (n : ℕ) :
    apeSmear S α n U = U ∧ ContinuousAt (apeSmear S α n) U := by
  induction n with
  | zero =>
    exact ⟨rfl, continuousAt_id⟩
  | succ k ih =>
    obtain ⟨hstep_fix, hstep_cont⟩ :=
      apeSmearStep_fixed_and_continuousAt_of_centralPM h0 h1 h2 h3 hα0 hα5 hU
    unfold apeSmear at ih ⊢
    rw [Function.iterate_succ_apply', ih.1, hstep_fix]
    refine ⟨rfl, ?_⟩
    have hcomp : ContinuousAt (apeSmearStep S α ∘ (apeSmearStep S α)^[k]) U :=
      ContinuousAt.comp (by rw [ih.1]; exact hstep_cont) ih.2
    simpa only [Function.iterate_succ'] using hcomp

/-- Any gauge-invariant observable continuous at two separating points has strictly positive
ground-state variance, hence `centeredMark S E f hf ≠ 0` unconditionally. -/
theorem centeredMark_ne_zero_of_continuousAt_separating {S : SpatialSlice} {β : ℝ}
    (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {U₁ U₂ : SpatialConfig S} (h1 : ContinuousAt f U₁) (h2 : ContinuousAt f U₂)
    (hne : f U₁ ≠ f U₂) :
    centeredMark S E f hf ≠ 0 := by
  set μ := sliceHaar S
  set c := ∫ U, f U * E.ψ0 U ^ 2 ∂μ
  -- Pick `U*` among `U₁, U₂` with `f U* ≠ c`.
  have hex : ∃ U₀ : SpatialConfig S, ContinuousAt f U₀ ∧ f U₀ ≠ c := by
    by_cases h : f U₁ = c
    · exact ⟨U₂, h2, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨U₁, h1, h⟩
  obtain ⟨U₀, hcont, hfc⟩ := hex
  set δ := |f U₀ - c| / 2
  have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hfc))
  -- Open neighborhood of `U₀` on which `δ < |f U - c|`.
  have hnhds : {U : SpatialConfig S | δ < |f U - c|} ∈ 𝓝 U₀ := by
    have hca : ContinuousAt (fun U => |f U - c|) U₀ :=
      continuous_abs.continuousAt.comp (hcont.sub continuousAt_const)
    have hlt : δ < |f U₀ - c| := by dsimp [δ]; linarith [abs_pos.mpr (sub_ne_zero.mpr hfc)]
    exact hca.eventually (Ioi_mem_nhds hlt)
  obtain ⟨O, hOsub, hOopen, hU₀O⟩ := mem_nhds_iff.mp hnhds
  have hOpos : 0 < μ.real O := by
    have hneO : O.Nonempty := ⟨U₀, hU₀O⟩
    have hmpos : 0 < μ O := hOopen.measure_pos μ hneO
    exact ENNReal.toReal_pos hmpos.ne' (measure_ne_top μ O)
  -- Express `‖centeredMark S E f hf‖² = ∫ (f U - c)² * (E.ψ0 U)² ∂μ`.
  obtain ⟨Bf, hBf⟩ := f.bounded'
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf U₀)
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ U₀)
  have hvc_inner : ⟪psi0Phys S E, sliceMulPhysOp S f hf (psi0Phys S E)⟫ = c := by
    change ⟪obsToL2 S E.ψ0, sliceMulOpL2 S f (obsToL2 S E.ψ0)⟫ = c
    rw [sliceMulOpL2_obsToL2, obsToL2_inner, l2Inner]
    refine integral_congr_ae (.of_forall fun U => ?_)
    change E.ψ0 U * (f U * E.ψ0 U) = f U * E.ψ0 U ^ 2
    ring
  have hnorm_sq : ‖centeredMark S E f hf‖ ^ 2 = ∫ U, (f U - c) ^ 2 * E.ψ0 U ^ 2 ∂μ := by
    have hvec : ((centeredMark S E f hf : physSubspace S) : Lp ℝ 2 μ) =
        obsToL2 S (mulObs S f E.ψ0 - c • E.ψ0) := by
      change sliceMulOpL2 S f (obsToL2 S E.ψ0) -
          ⟪psi0Phys S E, sliceMulPhysOp S f hf (psi0Phys S E)⟫ • obsToL2 S E.ψ0 = _
      rw [hvc_inner, sliceMulOpL2_obsToL2]
      apply Lp.ext
      filter_upwards [obsToL2_coeFn_ae S (mulObs S f E.ψ0 - c • E.ψ0),
        obsToL2_coeFn_ae S (mulObs S f E.ψ0), obsToL2_coeFn_ae S E.ψ0,
        Lp.coeFn_sub (obsToL2 S (mulObs S f E.ψ0)) (c • obsToL2 S E.ψ0),
        Lp.coeFn_smul c (obsToL2 S E.ψ0)] with U h1' h2' h3' h4' h5'
      rw [h1', h4', Pi.sub_apply, h2', h5', Pi.smul_apply, h3']
      rfl
    rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, hvec, obsToL2_inner, l2Inner]
    refine integral_congr_ae (.of_forall fun U => ?_)
    change (f U * E.ψ0 U - c * E.ψ0 U) * (f U * E.ψ0 U - c * E.ψ0 U) = (f U - c) ^ 2 * E.ψ0 U ^ 2
    ring
  -- Show `∫ (f U - c)² * (E.ψ0 U)² ∂μ > 0` by restricting to `O` (where integrand is strictly positive).
  set Φ : SpatialConfig S → ℝ := fun U => (f U - c) ^ 2 * E.ψ0 U ^ 2
  have hΦ_nonneg : ∀ U, 0 ≤ Φ U := fun U => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hΦ_int : Integrable Φ μ := by
    refine Integrable.of_bound
      ((((f.measurable'.sub measurable_const).pow_const 2).mul
        (E.ψ0.measurable'.pow_const 2)).aestronglyMeasurable) ((Bf + |c|) ^ 2 * Bψ ^ 2)
      (Eventually.of_forall fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_nonneg U)]
    have h1' : |f U - c| ≤ Bf + |c| :=
      (by simpa using abs_sub_le (f U) 0 c : |f U - c| ≤ |f U| + |c|).trans
        (add_le_add (hBf U) le_rfl)
    have h2' : (f U - c) ^ 2 ≤ (Bf + |c|) ^ 2 := by
      rw [← sq_abs (f U - c)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
    have h3' : E.ψ0 U ^ 2 ≤ Bψ ^ 2 := by
      rw [← sq_abs (E.ψ0 U)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBψ U) 2
    exact mul_le_mul h2' h3' (sq_nonneg _) (sq_nonneg _)
  -- Since `E.ψ0 U > 0` everywhere, `Φ U > 0` on `O`, so `∫ Φ > 0`.
  have hpos_int : 0 < ∫ U, Φ U ∂μ := by
    by_contra hle
    push Not at hle
    have hzero : ∫ U, Φ U ∂μ = 0 := le_antisymm hle (integral_nonneg hΦ_nonneg)
    have hae : Φ =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hΦ_nonneg) hΦ_int).mp hzero
    have hOzero : μ O = 0 := by
      refine measure_mono_null (fun U hUO => ?_) hae
      intro hΦ0
      have hgt : δ < |f U - c| := hOsub hUO
      have hsq1 : 0 < (f U - c) ^ 2 := by
        rw [← sq_abs]; exact pow_pos (hδ.trans hgt) 2
      have hsq2 : 0 < E.ψ0 U ^ 2 := pow_pos (E.ψ0_pos U) 2
      exact (mul_pos hsq1 hsq2).ne' hΦ0
    rw [Measure.real, hOzero, ENNReal.toReal_zero] at hOpos
    exact lt_irrefl 0 hOpos
  intro hz
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm_sq
  dsimp only [Φ] at hpos_int
  exact hpos_int.ne' hnorm_sq.symm

private theorem spatialTorus3D_p0_inj (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p0 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

private theorem spatialTorus3D_p1_inj (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p1 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p2_inj (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p2 := by
  intro ⟨⟨x1, x2, x3⟩, d⟩ ⟨⟨y1, y2, y3⟩, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;>
    rcases h with ⟨rfl, rfl, rfl⟩ <;> rfl

private theorem spatialTorus3D_p3_inj (M : ℕ) [NeZero M] :
    Function.Injective (spatialTorus3D M).p3 := by
  intro ⟨x, d⟩ ⟨y, e⟩ h
  fin_cases d <;> fin_cases e <;> simp [spatialTorus3D] at h <;> exact Prod.ext h rfl

/-- **Unconditional `hNonzero` discharge on `spatialTorus3D M` (`2 ≤ M`, `0 ≤ α < 1/5`):**
For EVERY coupling `β : ℝ`, EVERY `PrincipalEigenpair`, and EVERY smearing iteration `n : ℕ`,
`smearedSpatialPlaqVec (spatialTorus3D M) E α n ≠ 0`. -/
theorem smearedSpatialPlaqVec_ne_zero_of_spatialTorus3D {M : ℕ} [NeZero M] (hM : 2 ≤ M)
    {β α : ℝ} (E : PrincipalEigenpair (spatialTorus3D M) β)
    (hα0 : 0 ≤ α) (hα5 : α < 1 / 5) (n : ℕ) :
    smearedSpatialPlaqVec (spatialTorus3D M) E α n ≠ 0 := by
  let S := spatialTorus3D M
  let p₀ : S.Plaq := ((0, 0, 0), ⟨0, by omega⟩)
  let e₀ : S.Edge := S.p0 p₀
  let U₁ : SpatialConfig S := fun _ => 1
  let U₂ : SpatialConfig S := fun e => if e = e₀ then negOneSU2 else 1
  have hU₁ : IsCentralPM S U₁ := fun _ => Or.inl rfl
  have hU₂ : IsCentralPM S U₂ := fun e => by dsimp [U₂]; split_ifs; exact Or.inr rfl; exact Or.inl rfl
  obtain ⟨hfix1, hcont1⟩ := apeSmear_fixed_and_continuousAt_of_centralPM
    (spatialTorus3D_p0_inj M) (spatialTorus3D_p1_inj M)
    (spatialTorus3D_p2_inj M) (spatialTorus3D_p3_inj M) hα0 hα5 hU₁ n
  obtain ⟨hfix2, hcont2⟩ := apeSmear_fixed_and_continuousAt_of_centralPM
    (spatialTorus3D_p0_inj M) (spatialTorus3D_p1_inj M)
    (spatialTorus3D_p2_inj M) (spatialTorus3D_p3_inj M) hα0 hα5 hU₂ n
  have hobs_cont : ∀ U, ContinuousAt (apeSmear S α n) U →
      ContinuousAt (smearedSpatialPlaqSumObs S α n) U := by
    intro U hU
    change ContinuousAt (fun V => spatialWilsonAction S (apeSmear S α n V)) U
    exact (continuous_spatialWilsonAction S).continuousAt.comp hU
  -- Evaluate at `U₁`: every plaquette holonomy is `1`, so sum = `|P|`.
  have hval1 : smearedSpatialPlaqSumObs S α n U₁ = (Fintype.card S.Plaq : ℝ) := by
    change ∑ p : S.Plaq, halfReTr (plaqHolonomy S (apeSmear S α n U₁) p) = _
    rw [hfix1]
    have hall : ∀ p : S.Plaq, halfReTr (plaqHolonomy S U₁ p) = 1 := fun p => by
      have : plaqHolonomy S U₁ p = 1 := by simp [plaqHolonomy, U₁]
      rw [this, halfReTr_one]
    simp [hall]
  -- Evaluate at `U₂`: `p₀` has holonomy `negOneSU2` (`halfReTr = -1`), others `≤ 1`, so sum `< |P|`.
  have hval2_lt : smearedSpatialPlaqSumObs S α n U₂ < (Fintype.card S.Plaq : ℝ) := by
    change ∑ p : S.Plaq, halfReTr (plaqHolonomy S (apeSmear S α n U₂) p) < _
    rw [hfix2]
    have hp0_hol : plaqHolonomy S U₂ p₀ = negOneSU2 := by
      have hne1 : S.p1 p₀ ≠ e₀ := by
        intro h; have := congrArg Prod.snd h; simp [S, p₀, e₀, spatialTorus3D] at this
      have hne2 : S.p2 p₀ ≠ e₀ := by
        intro h
        have h1 : ((0 : Fin M) + 1) = (0 : Fin M) := by
          have := congrArg (fun x => x.1.2.1) h
          simpa [S, p₀, e₀, spatialTorus3D] using this
        have h2 : (1 : Fin M) = 0 := by simpa using h1
        have h3 : (1 : Fin M).val = (0 : Fin M).val := congrArg Fin.val h2
        have h4 : (1 : ℕ) % M = 1 := Nat.mod_eq_of_lt (by omega)
        simp at h3
        omega
      have hne3 : S.p3 p₀ ≠ e₀ := by
        intro h; have := congrArg Prod.snd h; simp [S, p₀, e₀, spatialTorus3D] at this
      simp [plaqHolonomy, U₂, e₀, hne1, hne2, hne3]
    have hlt_p0 : halfReTr (plaqHolonomy S U₂ p₀) < 1 := by
      rw [hp0_hol, halfReTr_negOneSU2]; norm_num
    have hle_all : ∀ p : S.Plaq, halfReTr (plaqHolonomy S U₂ p) ≤ 1 := fun p =>
      (halfReTr_mem_Icc _).2
    have hsum_lt :
        (∑ p : S.Plaq, halfReTr (plaqHolonomy S U₂ p)) < ∑ _p : S.Plaq, (1 : ℝ) :=
      Finset.sum_lt_sum (fun p _ => hle_all p) ⟨p₀, Finset.mem_univ p₀, hlt_p0⟩
    simpa using hsum_lt
  have hsep : smearedSpatialPlaqSumObs S α n U₁ ≠ smearedSpatialPlaqSumObs S α n U₂ :=
    ne_of_gt (by linarith)
  unfold smearedSpatialPlaqVec
  exact centeredMark_ne_zero_of_continuousAt_separating E
    (smearedSpatialPlaqSumObs S α n) (smearedSpatialPlaqSumObs_gaugeInvariant S α n)
    (hobs_cont U₁ hcont1) (hobs_cont U₂ hcont2) hsep

/-! ## 2. Exact two-slice Dirichlet form & temporal-plaquette action upper bound -/

/-- Normalized two-slice ground-state weight `ψ₀(U₀) K_β(U₀, U₁) ψ₀(U₁) / r₀`. -/
def twoSliceWeight (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (U₀ U₁ : SpatialConfig S) : ℝ :=
  E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ / E.r0

/-- Expected sum of temporal plaquette defects under the two-slice ground-state measure. -/
def twoSliceExpectedTemporalDefect (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β) : ℝ :=
  ∫ U₀, (∫ U₁, (∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹))) *
    twoSliceWeight S E U₀ U₁ ∂(sliceHaar S)) ∂(sliceHaar S)

theorem twoSliceWeight_nonneg (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (U₀ U₁ : SpatialConfig S) :
    0 ≤ twoSliceWeight S E U₀ U₁ := by
  unfold twoSliceWeight wilsonTransferKernel
  have h0 := (E.ψ0_pos U₀).le
  have h1 := (E.ψ0_pos U₁).le
  have hr := E.r0_pos.le
  positivity

private theorem transferOp_psi0_eq (S : SpatialSlice) {β : ℝ} (E : PrincipalEigenpair S β)
    (U₀ : SpatialConfig S) :
    ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂(sliceHaar S) = E.r0 * E.ψ0 U₀ := by
  have h := congrArg (fun (g : BoundedMeasurableObs (SpatialConfig S)) => g U₀) E.eigen
  exact h

/-- **Exact two-slice Dirichlet form identity:**
For ANY gauge-invariant observable `f` and `v = centeredMark S E f hf`,
  `oneStepDirichletEnergy S E v =
     (1 / 2) * ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ`. -/
theorem oneStepDirichletEnergy_eq_half_twoSlice_sq (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f) :
    oneStepDirichletEnergy S E (centeredMark S E f hf) =
      (1 / 2) * ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂(sliceHaar S))
        ∂(sliceHaar S) := by
  set μ := sliceHaar S
  set v := centeredMark S E f hf
  set x := sliceMulPhysOp S f hf (psi0Phys S E)
  set c := ⟪psi0Phys S E, x⟫
  -- First show `oneStepDirichletEnergy S E v = ‖x‖² - E.r0⁻¹ * ⟪x, physTransferOpL2 S β x⟫`.
  have hDir_x :
      oneStepDirichletEnergy S E v =
        ⟪x, x⟫ - E.r0⁻¹ * ⟪x, physTransferOpL2 S β x⟫ := by
    rw [oneStepDirichletEnergy_eq_inner]
    have hTfix : groundNormalizedWilsonTransfer S E (psi0Phys S E) = psi0Phys S E := by
      change E.r0⁻¹ • physTransferOpL2 S β (psi0Phys S E) = psi0Phys S E
      rw [physTransferOpL2_psi0Phys, smul_smul, inv_mul_cancel₀ E.r0_pos.ne', one_smul]
    have hTv : groundNormalizedWilsonTransfer S E v =
        groundNormalizedWilsonTransfer S E x - c • psi0Phys S E := by
      change groundNormalizedWilsonTransfer S E (x - c • psi0Phys S E) = _
      rw [map_sub, map_smul, hTfix]
    have hdiff : v - groundNormalizedWilsonTransfer S E v =
        x - groundNormalizedWilsonTransfer S E x := by
      rw [hTv]; change (x - c • psi0Phys S E) - _ = _; abel
    rw [hdiff]
    have horth : ⟪psi0Phys S E, x - groundNormalizedWilsonTransfer S E x⟫ = 0 := by
      rw [inner_sub_right]
      have hsymm : ⟪psi0Phys S E, groundNormalizedWilsonTransfer S E x⟫ =
          ⟪groundNormalizedWilsonTransfer S E (psi0Phys S E), x⟫ := by
        change ⟪psi0Phys S E, E.r0⁻¹ • physTransferOpL2 S β x⟫ =
          ⟪E.r0⁻¹ • physTransferOpL2 S β (psi0Phys S E), x⟫
        rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner,
          ← physTransferOpL2_selfAdjoint]
        symm
        rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left, ← Submodule.coe_inner]
      rw [hsymm, hTfix, sub_self]
    have hvx : ⟪v, x - groundNormalizedWilsonTransfer S E x⟫ =
        ⟪x, x - groundNormalizedWilsonTransfer S E x⟫ := by
      change ⟪x - c • psi0Phys S E, _⟫ = _
      rw [inner_sub_left]
      have hcz : ⟪c • psi0Phys S E, x - groundNormalizedWilsonTransfer S E x⟫ = 0 := by
        rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_left,
          ← Submodule.coe_inner, horth, mul_zero]
      rw [hcz, sub_zero]
    rw [hvx, inner_sub_right]
    congr 1
    change ⟪x, E.r0⁻¹ • physTransferOpL2 S β x⟫ = _
    rw [Submodule.coe_inner, Submodule.coe_smul, real_inner_smul_right, ← Submodule.coe_inner]
  -- Express `‖x‖²` and `E.r0⁻¹ * ⟪x, T x⟫` as integrals against `μ`.
  have hx_L2 : (x : Lp ℝ 2 μ) = obsToL2 S (mulObs S f E.ψ0) := by
    change sliceMulOpL2 S f (obsToL2 S E.ψ0) = _
    rw [sliceMulOpL2_obsToL2]
  have hxx : ⟪x, x⟫ = ∫ U₀, (f U₀) ^ 2 * E.ψ0 U₀ ^ 2 ∂μ := by
    rw [Submodule.coe_inner, hx_L2, obsToL2_inner, l2Inner]
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    change (f U₀ * E.ψ0 U₀) * (f U₀ * E.ψ0 U₀) = (f U₀) ^ 2 * E.ψ0 U₀ ^ 2
    ring
  have hxTx : E.r0⁻¹ * ⟪x, physTransferOpL2 S β x⟫ =
      ∫ U₀, (∫ U₁, f U₀ * f U₁ * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ := by
    have h1 : ⟪x, physTransferOpL2 S β x⟫ =
        l2Inner μ (mulObs S f E.ψ0) (transferOp S β (mulObs S f E.ψ0)) := by
      rw [Submodule.coe_inner]
      change ⟪(x : Lp ℝ 2 μ), transferOpL2 S β (x : Lp ℝ 2 μ)⟫ = _
      rw [hx_L2, transferOpL2_obsToL2, obsToL2_inner]
    rw [h1, l2Inner, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    change E.r0⁻¹ * ((f U₀ * E.ψ0 U₀) *
      ∫ U₁, wilsonTransferKernel S β U₀ U₁ * (f U₁ * E.ψ0 U₁) ∂μ) = _
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₁ => ?_)
    unfold twoSliceWeight
    ring
  -- Integrability bounds for splitting `(f U₀ - f U₁)² * twoSliceWeight`.
  obtain ⟨Bf, hBf⟩ := f.bounded'
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf (fun _ => 1))
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1 := (le_abs_self _).trans (hBψ U₀)
    have h2 := (le_abs_self _).trans (hBψ U₁)
    have h3 : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    have hr := E.r0_pos.le
    refine div_le_div_of_nonneg_right ?_ hr
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos U₁).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hInt_prod : ∀ (g : SpatialConfig S × SpatialConfig S → ℝ) (C : ℝ),
      Measurable g → (∀ q, |g q| ≤ C) → Integrable (fun q => g q * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    intro g C hg hC
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 1, fun _ => 1))
    refine Integrable.of_bound (hg.mul hW_meas).aestronglyMeasurable
      (C * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC q) (hW_bound q.1 q.2) (abs_nonneg _) hC0
  have hI1 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (f q.1) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    hInt_prod _ (Bf ^ 2) ((f.measurable'.comp measurable_fst).pow_const 2) fun q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBf q.1) 2
  have hI2 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    hInt_prod _ (Bf ^ 2) ((f.measurable'.comp measurable_snd).pow_const 2) fun q => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBf q.2) 2
  have hI12 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      f q.1 * f q.2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
    hInt_prod _ (Bf * Bf) ((f.measurable'.comp measurable_fst).mul (f.measurable'.comp measurable_snd))
      fun q => by rw [abs_mul]; exact mul_le_mul (hBf q.1) (hBf q.2) (abs_nonneg _) hBf0
  -- Evaluate the three iterated integrals
  have hA : ∫ U₀, (∫ U₁, (f U₀) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ = ⟪x, x⟫ := by
    rw [hxx]
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    have hinner : ∫ U₁, (f U₀) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ =
        ((f U₀) ^ 2 * E.ψ0 U₀ / E.r0) * ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U₁ => ?_)
      unfold twoSliceWeight; ring
    have heig := transferOp_psi0_eq S E U₀
    change ∫ U₁, wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁ ∂μ = E.r0 * E.ψ0 U₀ at heig
    dsimp only
    rw [hinner, heig]
    field_simp [E.r0_pos.ne']
  have hB : ∫ U₀, (∫ U₁, (f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ = ⟪x, x⟫ := by
    rw [integral_integral_swap hI2, hxx]
    refine integral_congr_ae (.of_forall fun U₁ => ?_)
    have hinner : ∫ U₀, (f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ =
        ((f U₁) ^ 2 * E.ψ0 U₁ / E.r0) * ∫ U₀, wilsonTransferKernel S β U₁ U₀ * E.ψ0 U₀ ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun U₀ => ?_)
      dsimp only
      have hsym := wilsonTransferKernel_symm S β U₀ U₁
      unfold twoSliceWeight
      rw [hsym]
      ring
    have heig := transferOp_psi0_eq S E U₁
    change ∫ U₀, wilsonTransferKernel S β U₁ U₀ * E.ψ0 U₀ ∂μ = E.r0 * E.ψ0 U₁ at heig
    dsimp only
    rw [hinner, heig]
    field_simp [E.r0_pos.ne']
  -- Combine into `(f U₀ - f U₁)² = f U₀² + f U₁² - 2 f U₀ f U₁`
  have hsplit :
      ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ =
        (∫ U₀, (∫ U₁, (f U₀) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ) +
        (∫ U₀, (∫ U₁, (f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ) -
        2 * (∫ U₀, (∫ U₁, f U₀ * f U₁ * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ) := by
    rw [← integral_prod _ hI1, ← integral_prod _ hI2, ← integral_prod _ hI12]
    have hprod_eq :
        ∫ U₀, (∫ U₁, (f U₀ - f U₁) ^ 2 * twoSliceWeight S E U₀ U₁ ∂μ) ∂μ =
          ∫ q : SpatialConfig S × SpatialConfig S,
            (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2 ∂(μ.prod μ) :=
      (integral_prod _ (hInt_prod _ ((Bf + Bf) ^ 2)
        (((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2)
        fun q => by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hBf q.1) (hBf q.2))) 2)).symm
    rw [hprod_eq]
    have h12 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        (f q.1) ^ 2 * twoSliceWeight S E q.1 q.2 + (f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) :=
      hI1.add hI2
    have h2 : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
        2 * (f q.1 * f q.2 * twoSliceWeight S E q.1 q.2)) (μ.prod μ) :=
      hI12.const_mul 2
    have hfun : (fun q : SpatialConfig S × SpatialConfig S =>
        (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) =
        fun q => ((f q.1) ^ 2 * twoSliceWeight S E q.1 q.2 +
          (f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) -
          2 * (f q.1 * f q.2 * twoSliceWeight S E q.1 q.2) := by
      funext q; ring
    rw [hfun, integral_sub h12 h2, integral_add hI1 hI2, integral_const_mul]
  rw [hsplit, hA, hB, ← hxTx, hDir_x]
  ring

/-- **Exact `S³` temporal-defect identity:**
`sqNorm4 (q(U) - q(V)) = 2 * (1 - halfReTr (U * V⁻¹))` for all `U, V ∈ SU(2)`. -/
theorem quatDiffSq_eq_two_mul_temporalDefect (U V : SU2Mat) :
    sqNorm4 (fun i => (su2ToS3 U).1 i - (su2ToS3 V).1 i) =
      2 * (1 - halfReTr (U * V⁻¹)) := by
  have hdot :
      (su2ToS3 U).1 0 * (su2ToS3 V).1 0 + (su2ToS3 U).1 1 * (su2ToS3 V).1 1 +
        (su2ToS3 U).1 2 * (su2ToS3 V).1 2 + (su2ToS3 U).1 3 * (su2ToS3 V).1 3 =
      halfReTr (U * V⁻¹) := by
    have hU := su2Mat_entries U
    have hV := su2Mat_entries V
    have hVinv : V⁻¹.val = star V.val := rfl
    unfold halfReTr su2ToS3
    rw [Matrix.trace_fin_two]
    change (U.val 0 0).re * (V.val 0 0).re + (U.val 0 0).im * (V.val 0 0).im +
        (U.val 0 1).re * (V.val 0 1).re + (U.val 0 1).im * (V.val 0 1).im =
      ((U.val * V⁻¹.val) 0 0 + (U.val * V⁻¹.val) 1 1).re / 2
    rw [hVinv]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hU.1, hU.2.1, hV.1, hV.2.1, Complex.mul_re]
    ring
  have hu := (su2ToS3 U).2
  have hv := (su2ToS3 V).2
  unfold sqNorm4 at hu hv ⊢
  linarith [sq_nonneg ((su2ToS3 U).1 0), hdot]

/-- **Temporal-link Lipschitz → temporal-plaquette action upper bound on Dirichlet energy:**
If `(f U₀ - f U₁)² ≤ L_f² * ∑ e, sqNorm4 (q(U₀ e) - q(U₁ e))` for all `U₀, U₁`, then
  `oneStepDirichletEnergy S E (centeredMark S E f hf) ≤ L_f² * twoSliceExpectedTemporalDefect S E`. -/
theorem oneStepDirichletEnergy_le_of_lip_temporalDefect (S : SpatialSlice) {β : ℝ}
    (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (hf : IsGaugeInvariantObs S f)
    {L_f : ℝ}
    (hLip : ∀ U₀ U₁ : SpatialConfig S,
      (f U₀ - f U₁) ^ 2 ≤
        L_f ^ 2 * ∑ e : S.Edge, sqNorm4 (fun i => (su2ToS3 (U₀ e)).1 i - (su2ToS3 (U₁ e)).1 i)) :
    oneStepDirichletEnergy S E (centeredMark S E f hf) ≤
      L_f ^ 2 * twoSliceExpectedTemporalDefect S E := by
  set μ := sliceHaar S
  rw [oneStepDirichletEnergy_eq_half_twoSlice_sq S E f hf]
  unfold twoSliceExpectedTemporalDefect
  have hrewrite :
      L_f ^ 2 * ∫ U₀, (∫ U₁, (∑ e : S.Edge, (1 - halfReTr (U₀ e * (U₁ e)⁻¹))) *
          twoSliceWeight S E U₀ U₁ ∂μ) ∂μ =
        (1 / 2) * ∫ U₀, (∫ U₁, (L_f ^ 2 * ∑ e : S.Edge,
            sqNorm4 (fun i => (su2ToS3 (U₀ e)).1 i - (su2ToS3 (U₁ e)).1 i)) *
          twoSliceWeight S E U₀ U₁ ∂μ) ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₀ => ?_)
    dsimp only
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U₁ => ?_)
    simp_rw [quatDiffSq_eq_two_mul_temporalDefect, ← Finset.mul_sum]
    ring
  rw [hrewrite]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  -- Integrability of both sides on `μ.prod μ`
  obtain ⟨Bf, hBf⟩ := f.bounded'
  obtain ⟨Bψ, hBψ⟩ := E.ψ0.bounded'
  obtain ⟨BK, hBK⟩ := (wilsonTransferKernelBM S β).bounded'
  have hBψ0 : 0 ≤ Bψ := (abs_nonneg _).trans (hBψ (fun _ => 1))
  have hBK0 : 0 ≤ BK := (abs_nonneg _).trans (hBK (fun _ => 1) (fun _ => 1))
  have hW_bound : ∀ U₀ U₁, |twoSliceWeight S E U₀ U₁| ≤ Bψ ^ 2 * BK / E.r0 := fun U₀ U₁ => by
    rw [abs_of_nonneg (twoSliceWeight_nonneg S E U₀ U₁)]
    unfold twoSliceWeight
    have h1 := (le_abs_self _).trans (hBψ U₀)
    have h2 := (le_abs_self _).trans (hBψ U₁)
    have h3 : wilsonTransferKernel S β U₀ U₁ ≤ BK := (le_abs_self _).trans (hBK U₀ U₁)
    refine div_le_div_of_nonneg_right ?_ E.r0_pos.le
    calc E.ψ0 U₀ * wilsonTransferKernel S β U₀ U₁ * E.ψ0 U₁
        = (E.ψ0 U₀ * E.ψ0 U₁) * wilsonTransferKernel S β U₀ U₁ := by ring
      _ ≤ (Bψ * Bψ) * BK := mul_le_mul (mul_le_mul h1 h2 (E.ψ0_pos U₁).le hBψ0) h3
          (by unfold wilsonTransferKernel; positivity) (mul_nonneg hBψ0 hBψ0)
      _ = Bψ ^ 2 * BK := by ring
  have hW_meas : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
      twoSliceWeight S E q.1 q.2) := by
    unfold twoSliceWeight
    exact (((E.ψ0.measurable'.comp measurable_fst).mul
      (wilsonTransferKernelBM S β).measurable').mul
      (E.ψ0.measurable'.comp measurable_snd)).div_const E.r0
  have hLHS_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (f q.1 - f q.2) ^ 2 * twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    have hBf0 : 0 ≤ Bf := (abs_nonneg _).trans (hBf (fun _ => 1))
    refine Integrable.of_bound
      ((((f.measurable'.comp measurable_fst).sub (f.measurable'.comp measurable_snd)).pow_const 2).mul
        hW_meas).aestronglyMeasurable
      ((Bf + Bf) ^ 2 * (Bψ ^ 2 * BK / E.r0)) (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hBf q.1) (hBf q.2))) 2)
      (hW_bound q.1 q.2) (abs_nonneg _) (by positivity)
  have hRHS_int : Integrable (fun q : SpatialConfig S × SpatialConfig S =>
      (L_f ^ 2 * ∑ e : S.Edge,
        sqNorm4 (fun i => (su2ToS3 (q.1 e)).1 i - (su2ToS3 (q.2 e)).1 i)) *
        twoSliceWeight S E q.1 q.2) (μ.prod μ) := by
    have hmeas_sum : Measurable (fun q : SpatialConfig S × SpatialConfig S =>
        ∑ e : S.Edge, 2 * (1 - halfReTr (q.1 e * (q.2 e)⁻¹))) := by
      refine Finset.measurable_sum Finset.univ fun e _ => ?_
      have hc : Continuous (fun q : SpatialConfig S × SpatialConfig S =>
          2 * (1 - halfReTr (q.1 e * (q.2 e)⁻¹))) :=
        continuous_const.mul (continuous_const.sub (continuous_halfReTr.comp
          (((continuous_apply e).comp continuous_fst).mul
            ((continuous_apply e).comp continuous_snd).inv)))
      exact hc.measurable
    have hfun_eq : (fun q : SpatialConfig S × SpatialConfig S =>
        (L_f ^ 2 * ∑ e : S.Edge,
          sqNorm4 (fun i => (su2ToS3 (q.1 e)).1 i - (su2ToS3 (q.2 e)).1 i)) *
          twoSliceWeight S E q.1 q.2) =
        fun q => (L_f ^ 2 * ∑ e : S.Edge, 2 * (1 - halfReTr (q.1 e * (q.2 e)⁻¹))) *
          twoSliceWeight S E q.1 q.2 := by
      funext q; simp_rw [quatDiffSq_eq_two_mul_temporalDefect]
    rw [hfun_eq]
    refine Integrable.of_bound ((measurable_const.mul hmeas_sum).mul hW_meas).aestronglyMeasurable
      ((L_f ^ 2 * (4 * (Fintype.card S.Edge : ℝ))) * (Bψ ^ 2 * BK / E.r0))
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hsum_nn : 0 ≤ ∑ e : S.Edge, 2 * (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) :=
      Finset.sum_nonneg fun e _ => by linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).2]
    have hsum_ub : ∑ e : S.Edge, 2 * (1 - halfReTr (q.1 e * (q.2 e)⁻¹)) ≤
        4 * (Fintype.card S.Edge : ℝ) := by
      calc ∑ e : S.Edge, 2 * (1 - halfReTr (q.1 e * (q.2 e)⁻¹))
          ≤ ∑ _e : S.Edge, (4 : ℝ) := Finset.sum_le_sum fun e _ => by
            linarith [(halfReTr_mem_Icc (q.1 e * (q.2 e)⁻¹)).1]
        _ = 4 * (Fintype.card S.Edge : ℝ) := by simp [mul_comm]
    refine mul_le_mul ?_ (hW_bound q.1 q.2) (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg L_f) hsum_nn)]
    exact mul_le_mul_of_nonneg_left hsum_ub (sq_nonneg L_f)
  rw [← integral_prod _ hLHS_int, ← integral_prod _ hRHS_int]
  exact integral_mono hLHS_int hRHS_int fun q =>
    mul_le_mul_of_nonneg_right (hLip q.1 q.2) (twoSliceWeight_nonneg S E q.1 q.2)

/-! ## 3. Reduced continuum consumer (`hNonzero` discharged, Dirichlet reduced to temporal defect) -/

/-- **Phase 3 reduced continuum consumer:**
On any sequence of 3D spatial tori `spatialTorus3D (M k)` (`2 ≤ M k`, `0 ≤ α < 1/5`):
- `hNonzero` (`smearedSpatialPlaqVec ≠ 0`) is **completely discharged unconditionally**.
- The `O(a)` Dirichlet energy premise is reduced to an explicit link-Lipschitz constant `L_k`
  and temporal-plaquette action bound `L_k² * twoSliceExpectedTemporalDefect ≤ K * a_k * corr 0`. -/
theorem wilson_smeared_plaquette_temporalDefect_to_continuum_decay
    (M : ℕ → ℕ) [∀ k, NeZero (M k)] (hM : ∀ k, 2 ≤ M k)
    {β a : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    (E : ∀ k, PrincipalEigenpair (spatialTorus3D (M k)) (β k))
    (D : ∀ k, Set (physSubspace (spatialTorus3D (M k)))) (lag : ℕ → ℕ)
    (L_lip : ℕ → ℝ)
    {α r₀ σ b K mass : ℝ} (hα0 : 0 ≤ α) (hα5 : α < 1 / 5)
    (hσ : 0 < σ) (hb : 0 < b) (hK : 0 ≤ K) (hMass : 0 < mass)
    (ha : ∀ k, 0 < a k) (ha_zero : Tendsto a atTop (nhds 0))
    (hLag : ∀ k, 1 ≤ lag k)
    (hJoint : ∃ᶠ k : ℕ in atTop,
      let S := spatialTorus3D (M k)
      let n := Nat.floor (r₀ / a k) ^ 2
      let f := smearedSpatialPlaqSumObs S α n
      let v := smearedSpatialPlaqVec S (E k) α n
      (∀ U₀ U₁ : SpatialConfig S,
        (f U₀ - f U₁) ^ 2 ≤
          L_lip k ^ 2 * ∑ e : S.Edge,
            sqNorm4 (fun i => (su2ToS3 (U₀ e)).1 i - (su2ToS3 (U₁ e)).1 i)) ∧
      (L_lip k ^ 2 * twoSliceExpectedTemporalDefect S (E k) ≤
        K * a k * corr S (E k) v 0) ∧
      (∀ x ∈ D k, ⟪psi0Phys S (E k), x⟫ = 0) ∧
      (∀ x, ⟪psi0Phys S (E k), x⟫ = 0 → x ∈ closure (D k)) ∧
      (∀ x ∈ D k, ∃ C : ℝ, ∃ᶠ j : ℕ in atTop,
        corr S (E k) x (lag k + j) ≤ C * (Real.exp (-mass * a k)) ^ j)) :
    let S := fun k => spatialTorus3D (M k)
    let v := fun k => smearedSpatialPlaqVec (S k) (E k) α (Nat.floor (r₀ / a k) ^ 2)
    let T := fun k => groundNormalizedWilsonTransfer (S k) (E k)
    let ψ := fun k => normalizedWilsonPreparedState (S k) (E k) (v k) (a k) σ +
      psi0Phys (S k) (E k)
    let S_lat : ℕ → ℕ → ℝ := fun k n => ⟪ψ k, ((T k) ^ n) (ψ k)⟫
    ∃ (φ : ℕ → ℕ) (S_cont : ℝ → ℝ)
      (hRP : ∀ (N : ℕ) (τ : Fin N → ℝ), (∀ i, 0 ≤ τ i) → ∀ f : Fin N → ℝ,
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, f i * f j * S_cont (τ i + τ j)),
      StrictMono φ ∧
      (∀ k, let j := φ k
            let n := Nat.floor (σ / a j) + 1
            Real.exp (-2 * (2 * K) * (σ + b)) * corr (S j) (E j) (v j) 0 ≤
              corr (S j) (E j) (v j) (n + n)) ∧
      (∀ t : ℝ, 0 ≤ t → Tendsto (fun k => S_phys a S_lat (φ k) t) atTop (nhds (S_cont t))) ∧
      (∀ t : ℝ, 0 ≤ t → |S_cont t - 1| ≤ 4 * Real.exp (-mass * t)) ∧
      (∃ ψ_exc : ContinuumOSHilbert S_cont hRP, (1 : ℝ) / 4 ≤ ‖ψ_exc‖ ^ 2) ∧
      (∀ Ω_cont : ContinuumOSHilbert S_cont hRP,
        ∃ φ_cont : ContinuumOSHilbert S_cont hRP,
          φ_cont ∉ Submodule.span ℝ ({Ω_cont} : Set _)) := by
  apply wilson_smeared_plaquette_dirichlet_to_continuum_decay
    (fun k => spatialTorus3D (M k)) hβ E D lag hσ hb hK hMass ha ha_zero hLag
    (fun k => smearedSpatialPlaqVec_ne_zero_of_spatialTorus3D (hM k) (E k) hα0 hα5 _)
  refine hJoint.mono fun k hk => ?_
  obtain ⟨hLip, hTemp, hRest⟩ := hk
  refine ⟨?_, hRest⟩
  exact (oneStepDirichletEnergy_le_of_lip_temporalDefect (spatialTorus3D (M k)) (E k)
    (smearedSpatialPlaqSumObs (spatialTorus3D (M k)) α (Nat.floor (r₀ / a k) ^ 2))
    (smearedSpatialPlaqSumObs_gaugeInvariant (spatialTorus3D (M k)) α (Nat.floor (r₀ / a k) ^ 2))
    hLip).trans hTemp

#print axioms continuousAt_projSU2_of_pos
#print axioms apeSmear_fixed_and_continuousAt_of_centralPM
#print axioms centeredMark_ne_zero_of_continuousAt_separating
#print axioms smearedSpatialPlaqVec_ne_zero_of_spatialTorus3D
#print axioms oneStepDirichletEnergy_eq_half_twoSlice_sq
#print axioms quatDiffSq_eq_two_mul_temporalDefect
#print axioms oneStepDirichletEnergy_le_of_lip_temporalDefect
#print axioms wilson_smeared_plaquette_temporalDefect_to_continuum_decay

end MathIR.YM.SU2WilsonSmearedDirichletDischarge
