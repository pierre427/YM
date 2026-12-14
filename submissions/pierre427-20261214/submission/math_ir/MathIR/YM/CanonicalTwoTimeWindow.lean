/-
  MathIR/YM/CanonicalTwoTimeWindow.lean
  -------------------------------------
  Directive Priority E (spectral non-escape / nontriviality side)
  (`leanprover/lean4:v4.32.0`, Mathlib).

  The pure-`Init` standalone module `proofs/lean/SchattenCheegerSpectralWindowBridge.lean`
  proves two-time spectral-window bounds for SUPPLIED finite spectral sums
  `specCorr = Σ c_j λ_j^t`.  This module instantiates the two-time window on the CANONICAL
  Wilson transfer operator: the correlators are the actual
  `G_f(n) = ⟨f, T_norm^n f⟩_{L²(Haar)}` of `transferOpNorm` (`CanonicalTransferOperatorVacuum`), and
  the spectral measure is constructed, not supplied.

  Results (all KERNEL-CHECKED):
  * `THilb E`: the canonical normalized transfer operator `r₀⁻¹ • wilsonTransferOpHilbert` on
    the completed slice space `CanonL2 S = SliceL2 (sliceHaar S)`, with
    `THilb_pow_embed : THilb^n (embed f) = embed (T_norm^n f)` for bounded observables `f`.
  * `THilb_symm`, `THilb_pos` (from the Osterwalder–Seiler identification
    `wilsonTransferKernel_eq_boltzmann`, `β ≥ 0`), `THilb_contr` (from
    `transferOpNorm_l2_contraction`, by density).
  * `canonSpec E f`: a finite Borel measure on `[0, 1]`, determined by its moments (the
    unconditional discrete Bernstein–Widder measure of `SU2UnconditionalPerronFrobeniusAndOSGap`;
    its identification with `⟨f, P(·) f⟩` for the projection-valued spectral measure is not
    proved here), with
    `canonCorr_eq_moment : ⟨f, T_norm^n f⟩ = ∫_{[0,1]} x^n d(canonSpec E f)`.
  * `two_time_window_le`: for ANY finite measure `ν` on `[0,1]` with moments `G`,
    `G(2t) − r^t G(t) ≤ ν((r, 1])` (abstract, real-valued).
  * `canonical_two_time_window`: if `G_f(t) ≥ γ₁ G_f(0)` and `G_f(2t) ≥ γ₂ G_f(t)` with
    `r^t ≤ γ₂`, then `canonSpec E f ((r,1]) ≥ γ₁ (γ₂ − r^t) ‖f‖²`.
  * `canonical_two_time_window_physical`: at lattice spacing `a`, fixed physical time `T`
    (`t = ⌈T/a⌉`) and energy cutoff `R` (`r = e^{−aR}`), the uniform ratio hypotheses
    `G_f(t) ≥ γ₁ G_f(0)`, `G_f(2t) ≥ γ₂ G_f(t)` with `γ₂ ≥ e^{−RT}` give
    `canonSpec E f ((e^{−aR}, 1]) ≥ γ₁ (γ₂ − e^{−RT}) ‖f‖²`, a bound with no dependence on `a`.
    Under `λ = e^{−aE}` the window `(e^{−aR}, 1]` is the energy window `[0, R)`: a fixed
    fraction of the spectral weight stays at physical energies below `R` (no escape to
    infinite energy), uniformly in the lattice spacing.

  OPEN INPUTS (named, not proved): the uniform correlator-ratio hypotheses `γ₁, γ₂` along the
  continuum trajectory.  This is the nontriviality side; it is complementary to the gap side
  (`BridgeOneFixedBoxTransfer`, `R2Assembly`: upper bounds on the same correlators).

  classification: derived_lemma.  scope: "exploratory_research".
  verification_level: 2 (audited: false, bridge_status: "unassessed").

  what_it_does_not_establish:
  - The ratio hypotheses on the actual Wilson correlators (open), or any mass gap.
  - That the trapped weight avoids energy exactly `0`: the window `(e^{−aR}, 1]` includes `λ = 1`.
    For `f` not orthogonal to `ψ₀` the vacuum alone contributes `|⟨f, ψ₀⟩|²` there, so the ratio
    hypotheses can then be met trivially; the meaningful use is `f ⊥ ψ₀`, and excluding `λ = 1`
    even then needs simplicity of the eigenvalue `1` on the completion.
  - For `T ≤ 0` the physical theorem degenerates to `t = 0` (sound but empty); use `T > 0`.
  - Any continuum limit or identification of the measures across lattice spacings.
-/
import MathIR.YM.ResamplingTransferComparator
import MathIR.YM.WilsonTransferOperatorBridge
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OSHilbertCompletion
open MathIR.YM.WilsonTransferOperator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.ResamplingTransferComparator

namespace MathIR.YM.CanonicalTwoTimeWindow

noncomputable section

/-! ### A real two-time window bound for measures on `[0, 1]` -/

section Window

/-- `x^{2t} − r^t x^t ≤ 1_{(r,1]}(x)` on `[0, 1]`. -/
lemma pointwise_window (t : ℕ) {r x : ℝ} (hr0 : 0 ≤ r) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    x ^ (2 * t) - r ^ t * x ^ t ≤ Set.indicator (Set.Ioc r 1) (fun _ => (1 : ℝ)) x := by
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hxt0 : 0 ≤ x ^ t := pow_nonneg hx0 t
  have hxt1 : x ^ t ≤ 1 := pow_le_one₀ hx0 hx1
  have hrt0 : 0 ≤ r ^ t := pow_nonneg hr0 t
  have h2 : x ^ (2 * t) = x ^ t * x ^ t := by rw [two_mul, pow_add]
  by_cases hxr : x ≤ r
  · have hle : x ^ t ≤ r ^ t := pow_le_pow_left₀ hx0 hxr t
    have hind : Set.indicator (Set.Ioc r 1) (fun _ => (1 : ℝ)) x = 0 :=
      Set.indicator_of_notMem (fun h => absurd h.1 (not_lt.mpr hxr)) _
    rw [hind, h2]
    nlinarith
  · have hmem : x ∈ Set.Ioc r 1 := ⟨lt_of_not_ge hxr, hx1⟩
    rw [Set.indicator_of_mem hmem, h2]
    nlinarith

/-- **Two-time window bound.**  For a finite measure `ν` on `ℝ` and its `[0,1]`-moments
`G n = ∫_{[0,1]} x^n dν`, `G(2t) − r^t G(t) ≤ ν((r, 1])` for `0 ≤ r`. -/
theorem two_time_window_le (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℕ) {r : ℝ} (hr0 : 0 ≤ r) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ (2 * t) ∂ν) - r ^ t * ∫ x in Set.Icc (0 : ℝ) 1, x ^ t ∂ν ≤
      (ν (Set.Ioc r 1)).toReal := by
  have hi1 : IntegrableOn (fun x : ℝ => x ^ (2 * t)) (Set.Icc 0 1) ν :=
    (continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun x : ℝ => x ^ t) (Set.Icc 0 1) ν :=
    (continuous_pow _).continuousOn.integrableOn_compact isCompact_Icc
  have hind : IntegrableOn (Set.indicator (Set.Ioc r 1) (fun _ => (1 : ℝ))) (Set.Icc 0 1) ν :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc).integrableOn
  have hlin : (∫ x in Set.Icc (0 : ℝ) 1, x ^ (2 * t) ∂ν) - r ^ t * ∫ x in Set.Icc (0 : ℝ) 1, x ^ t ∂ν =
      ∫ x in Set.Icc (0 : ℝ) 1, (x ^ (2 * t) - r ^ t * x ^ t) ∂ν := by
    rw [integral_sub hi1 (hi2.const_mul _), integral_const_mul]
  rw [hlin]
  calc ∫ x in Set.Icc (0 : ℝ) 1, (x ^ (2 * t) - r ^ t * x ^ t) ∂ν
      ≤ ∫ x in Set.Icc (0 : ℝ) 1, Set.indicator (Set.Ioc r 1) (fun _ => (1 : ℝ)) x ∂ν :=
        setIntegral_mono_on (hi1.sub (hi2.const_mul _)) hind measurableSet_Icc
          (fun x hx => pointwise_window t hr0 hx)
    _ ≤ ∫ x, Set.indicator (Set.Ioc r 1) (fun _ => (1 : ℝ)) x ∂ν :=
        setIntegral_le_integral ((integrable_const (1 : ℝ)).indicator measurableSet_Ioc)
          (Filter.Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
    _ = (ν (Set.Ioc r 1)).toReal := by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]; rfl

end Window

/-! ### The canonical transfer operator on the completed slice space -/

section Canonical

variable {S : SpatialSlice} {β : ℝ}

/-- The completed slice Hilbert space `L²(SpatialConfig S, Haar)`. -/
abbrev CanonL2 (S : SpatialSlice) := WilsonTransferOperator.SliceL2 (sliceHaar S)

/-- Embedding of bounded observables. -/
def embed (f : BoundedMeasurableObs (SpatialConfig S)) : CanonL2 S :=
  osToHilbert (WilsonTransferOperator.l2OSForm (sliceHaar S))
    (osMk (WilsonTransferOperator.l2OSForm (sliceHaar S)) f)

lemma inner_embed (f g : BoundedMeasurableObs (SpatialConfig S)) :
    ⟪embed f, embed g⟫ = l2Inner (sliceHaar S) f g := by
  unfold embed
  rw [osToHilbert_inner_mk]
  rfl

lemma embed_smul (c : ℝ) (f : BoundedMeasurableObs (SpatialConfig S)) :
    embed (c • f) = c • embed f := by
  unfold embed
  rw [map_smul, LinearIsometry.map_smul]

lemma norm_embed (f : BoundedMeasurableObs (SpatialConfig S)) :
    ‖embed f‖ = l2Norm (sliceHaar S) f := by
  rw [norm_eq_sqrt_real_inner, inner_embed, l2Inner_self_eq_l2NormSq]
  rfl

/-- The canonical normalized transfer operator on `CanonL2 S`. -/
def THilb (E : PrincipalEigenpair S β) : CanonL2 S →L[ℝ] CanonL2 S :=
  E.r0⁻¹ • WilsonTransferOperator.wilsonTransferOpHilbert (sliceHaar S) (wilsonTransferKernelBM S β)

lemma wilsonTransferOpLinear_eq (f : BoundedMeasurableObs (SpatialConfig S)) :
    wilsonTransferOpLinear (sliceHaar S) (wilsonTransferKernelBM S β) f = transferOp S β f := rfl

lemma THilb_embed (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    THilb E (embed f) = embed (transferOpNorm E f) := by
  unfold THilb
  change E.r0⁻¹ • WilsonTransferOperator.wilsonTransferOpHilbert (sliceHaar S)
    (wilsonTransferKernelBM S β) (embed f) = _
  unfold embed WilsonTransferOperator.wilsonTransferOpHilbert
  rw [osOpHilbert_apply_toHilbert, osOpQuot_mk, wilsonTransferOpLinear_eq]
  change E.r0⁻¹ • embed (transferOp S β f) = embed (E.r0⁻¹ • transferOp S β f)
  rw [embed_smul]

lemma THilb_pow_embed (E : PrincipalEigenpair S β) (n : ℕ)
    (f : BoundedMeasurableObs (SpatialConfig S)) :
    ((THilb E) ^ n) (embed f) = embed (((transferOpNorm E) ^ n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change THilb E (((THilb E) ^ n) (embed f)) = _
    rw [ih, THilb_embed, pow_succ', Module.End.mul_apply]

lemma THilb_symm (E : PrincipalEigenpair S β) (u v : CanonL2 S) :
    ⟪u, THilb E v⟫ = ⟪THilb E u, v⟫ := by
  unfold THilb
  change ⟪u, E.r0⁻¹ • WilsonTransferOperator.wilsonTransferOpHilbert (sliceHaar S)
      (wilsonTransferKernelBM S β) v⟫ =
    ⟪E.r0⁻¹ • WilsonTransferOperator.wilsonTransferOpHilbert (sliceHaar S)
      (wilsonTransferKernelBM S β) u, v⟫
  rw [inner_smul_right, real_inner_smul_left,
    WilsonTransferOperator.wilsonTransferOpHilbert_selfAdjoint (sliceHaar S)
      (wilsonTransferKernelBM S β) (fun x y => wilsonTransferKernel_symm S β x y) u v]

lemma isReflectionPositive_canonical (hβ : 0 ≤ β) :
    IsReflectionPositive (sliceHaar S) (wilsonTransferKernelBM S β) := by
  have hRP := osterwalder_seiler_boltzmann_reflection_positive (sliceHaar S)
    (negHalfSpatialObs S β) (fun _ => β) (fun _ => hβ)
    (fun i => linkCoordObs S ((coordEquiv S).symm i))
  have hK : (⇑(wilsonTransferKernelBM S β) : SpatialConfig S → SpatialConfig S → ℝ) =
      boltzmannKernel (negHalfSpatialObs S β) (fun _ => β)
        (fun i => linkCoordObs S ((coordEquiv S).symm i)) := by
    funext U V; exact wilsonTransferKernel_eq_boltzmann S β U V
  rw [hK]
  exact hRP

lemma THilb_pos (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (φ : CanonL2 S) :
    0 ≤ ⟪φ, THilb E φ⟫ := by
  unfold THilb
  change 0 ≤ ⟪φ, E.r0⁻¹ • WilsonTransferOperator.wilsonTransferOpHilbert (sliceHaar S)
    (wilsonTransferKernelBM S β) φ⟫
  rw [inner_smul_right]
  exact mul_nonneg (inv_nonneg.mpr E.r0_pos.le)
    (WilsonTransferOperator.wilsonTransferOpHilbert_pos (sliceHaar S) (wilsonTransferKernelBM S β)
      (isReflectionPositive_canonical hβ) φ)

lemma THilb_contr (E : PrincipalEigenpair S β) (φ : CanonL2 S) :
    ‖THilb E φ‖ ≤ ‖φ‖ := by
  have hclosed : IsClosed {ψ : CanonL2 S | ‖THilb E ψ‖ ≤ ‖ψ‖} :=
    isClosed_le (continuous_norm.comp (THilb E).continuous) continuous_norm
  refine (osToHilbert_denseRange (WilsonTransferOperator.l2OSForm (sliceHaar S))).induction_on φ
    hclosed fun u => ?_
  obtain ⟨f, rfl⟩ := osMk_surjective (WilsonTransferOperator.l2OSForm (sliceHaar S)) u
  change ‖THilb E (embed f)‖ ≤ ‖embed f‖
  rw [THilb_embed, norm_embed, norm_embed]
  exact transferOpNorm_l2_contraction E f

/-- The canonical correlator `G_f(n) = ⟨f, T_norm^n f⟩_{L²(Haar)}`. -/
def canonCorr (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S))
    (n : ℕ) : ℝ :=
  l2Inner (sliceHaar S) f (((transferOpNorm E) ^ n) f)

/-- The constructed spectral measure of `f` for the canonical transfer operator. -/
def canonSpec (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) : Measure ℝ :=
  discreteSpectralMeasure (THilb_symm E) (THilb_pos hβ E) (THilb_contr E) (embed f)

instance (hβ : 0 ≤ β) (E : PrincipalEigenpair S β) (f : BoundedMeasurableObs (SpatialConfig S)) :
    IsFiniteMeasure (canonSpec hβ E f) := by
  unfold canonSpec; infer_instance

/-- The canonical correlators are the moments of the constructed spectral measure. -/
theorem canonCorr_eq_moment (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (n : ℕ) :
    canonCorr E f n = ∫ x in Set.Icc (0 : ℝ) 1, x ^ n ∂(canonSpec hβ E f) := by
  unfold canonSpec canonCorr
  rw [← integral_discreteSpectralMeasure_pow, THilb_pow_embed, inner_embed]

/-- **Canonical two-time window.**  Uniform correlator ratios at time `t` trap a fixed
fraction of the spectral weight of `f` in `(r, 1]`. -/
theorem canonical_two_time_window (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) (t : ℕ) {r γ₁ γ₂ : ℝ}
    (hr0 : 0 ≤ r) (hγ₂ : r ^ t ≤ γ₂)
    (hcorr1 : γ₁ * canonCorr E f 0 ≤ canonCorr E f t)
    (hcorr2 : γ₂ * canonCorr E f t ≤ canonCorr E f (2 * t)) :
    γ₁ * (γ₂ - r ^ t) * l2Inner (sliceHaar S) f f ≤ (canonSpec hβ E f (Set.Ioc r 1)).toReal := by
  have hw := two_time_window_le (canonSpec hβ E f) t hr0
  rw [← canonCorr_eq_moment, ← canonCorr_eq_moment] at hw
  have h0 : canonCorr E f 0 = l2Inner (sliceHaar S) f f := by
    unfold canonCorr; rw [pow_zero]; rfl
  have ht0 : 0 ≤ canonCorr E f t := by
    rw [canonCorr_eq_moment hβ E f t]
    exact setIntegral_nonneg measurableSet_Icc fun x hx => pow_nonneg hx.1 t
  rw [← h0]
  have hstep : (γ₂ - r ^ t) * canonCorr E f t ≤ (canonSpec hβ E f (Set.Ioc r 1)).toReal := by
    nlinarith
  have hγ : 0 ≤ γ₂ - r ^ t := sub_nonneg.mpr hγ₂
  calc γ₁ * (γ₂ - r ^ t) * canonCorr E f 0 = (γ₂ - r ^ t) * (γ₁ * canonCorr E f 0) := by ring
    _ ≤ (γ₂ - r ^ t) * canonCorr E f t := mul_le_mul_of_nonneg_left hcorr1 hγ
    _ ≤ _ := hstep

/-- `e^{−aR⌈T/a⌉} ≤ e^{−RT}`. -/
lemma exp_pow_ceil_le {a R T : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    Real.exp (-(a * R)) ^ (⌈T / a⌉₊) ≤ Real.exp (-(R * T)) := by
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hc : T / a ≤ (⌈T / a⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : T ≤ a * (⌈T / a⌉₊ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hc ha.le
    rwa [mul_div_cancel₀ T ha.ne'] at this
  nlinarith

/-- **Physical-units two-time window (uniform in the lattice spacing).**  At lattice spacing
`a`, physical time `T` (`t = ⌈T/a⌉` steps) and energy cutoff `R`, uniform ratio hypotheses
with `γ₂ ≥ e^{−RT}` trap the fraction `γ₁ (γ₂ − e^{−RT})` of the spectral weight of `f` at
`λ ∈ (e^{−aR}, 1]`, i.e. at physical energies in `[0, R)`, with no dependence on `a`. -/
theorem canonical_two_time_window_physical (hβ : 0 ≤ β) (E : PrincipalEigenpair S β)
    (f : BoundedMeasurableObs (SpatialConfig S)) {a R T γ₁ γ₂ : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hγ₁ : 0 ≤ γ₁) (hγ₂ : Real.exp (-(R * T)) ≤ γ₂)
    (hcorr1 : γ₁ * canonCorr E f 0 ≤ canonCorr E f ⌈T / a⌉₊)
    (hcorr2 : γ₂ * canonCorr E f ⌈T / a⌉₊ ≤ canonCorr E f (2 * ⌈T / a⌉₊)) :
    γ₁ * (γ₂ - Real.exp (-(R * T))) * l2Inner (sliceHaar S) f f ≤
      (canonSpec hβ E f (Set.Ioc (Real.exp (-(a * R))) 1)).toReal := by
  have hpow := exp_pow_ceil_le (T := T) ha hR
  have hw := canonical_two_time_window hβ E f ⌈T / a⌉₊ (Real.exp_pos _).le
    (hpow.trans hγ₂) hcorr1 hcorr2
  have hff : 0 ≤ l2Inner (sliceHaar S) f f :=
    integral_nonneg fun U => mul_self_nonneg (f U)
  have hmono : γ₁ * (γ₂ - Real.exp (-(R * T))) * l2Inner (sliceHaar S) f f ≤
      γ₁ * (γ₂ - Real.exp (-(a * R)) ^ ⌈T / a⌉₊) * l2Inner (sliceHaar S) f f := by
    apply mul_le_mul_of_nonneg_right _ hff
    apply mul_le_mul_of_nonneg_left _ hγ₁
    linarith
  exact hmono.trans hw

end Canonical

end

end MathIR.YM.CanonicalTwoTimeWindow

#print axioms MathIR.YM.CanonicalTwoTimeWindow.two_time_window_le
#print axioms MathIR.YM.CanonicalTwoTimeWindow.THilb_pow_embed
#print axioms MathIR.YM.CanonicalTwoTimeWindow.THilb_pos
#print axioms MathIR.YM.CanonicalTwoTimeWindow.THilb_contr
#print axioms MathIR.YM.CanonicalTwoTimeWindow.canonCorr_eq_moment
#print axioms MathIR.YM.CanonicalTwoTimeWindow.canonical_two_time_window
#print axioms MathIR.YM.CanonicalTwoTimeWindow.canonical_two_time_window_physical
