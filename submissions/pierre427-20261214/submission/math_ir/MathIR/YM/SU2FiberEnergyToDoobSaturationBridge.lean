/-
  Saturated fibre energy and fixed-cutoff comparison (CPG 3949).

  The product-Haar example has unit squared norm with unnormalized
  single-coordinate energy growing with the number of free coordinates.
  The Doob estimates separately bound dissipation in the Wilson L² norm.
  The Haar example by itself gives no Wilson comparator counterexample
  on the matched observable sector.

  satFiberEnergy integrates 1 - exp(-t λ) for a supplied finite spectral
  measure. It is bounded by the positive spectral mass and preserves a
  gap lower bound with factor 1 - exp(-t γ). The random-scan calculation
  tracks the corresponding change in time and gap.

  The finite-cutoff application assumes integrability and identifies the
  supplied positive spectral mass with actual fibre variance. It retains
  the exp(24 β L³) loss. The uniform reduction also assumes a lower bound
  on t γ and a saturated-to-Doob comparison with an explicit error term.
  Constructing the actual fibre spectral measure, estimating the coarse
  good set and its exceptional weight, and proving the uniform comparison
  remain open.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.CanonicalTransferOperatorVacuum
import MathIR.YM.SU2MultiscaleSpectralAssemblyBridge
import MathIR.YM.SU2WilsonNestedBlockingInstantiationBridge
import MathIR.YM.SU2FirstScaleIncrementCoercivityBridge
import MathIR.YM.SU2StraightLinkFiberDisintegrationBridge
import MathIR.YM.SU2StraightLinkFiberDirichletBridge

set_option maxHeartbeats 800000
set_option autoImplicit false

open scoped BigOperators NNReal ENNReal
open MeasureTheory Filter Set
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2MultiscaleSpectralAssembly
open MathIR.YM.SU2WilsonNestedBlockingInstantiation
open MathIR.YM.SU2FirstScaleIncrementCoercivity
open MathIR.YM.SU2StraightLinkFiberDisintegration
open MathIR.YM.SU2StraightLinkFiberDirichlet

namespace MathIR.YM.SU2FiberEnergyToDoobSaturation

noncomputable section

-- ============================================================================
-- Section 1: Exact High-Frequency Obstruction to the Unnormalized Fibre Sum
-- ============================================================================

section HighFrequencyObstruction

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **Upper Bound on `doobDissip E k f` (Contraction Bound):**
For ANY `k : ℕ` and ANY `f`, `doobDissip E k f ≤ 2 * l2NormSq (groundStateMeasure E) f`. -/
theorem doobDissip_le_two_mul_l2NormSq (E : PrincipalEigenpair (spatialTorus3D L) β)
    (k : ℕ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L))) :
    doobDissip E k f ≤ 2 * l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let g := (doobMarkovOp E)^[k] f
  have hcontr : l2NormSq π g ≤ l2NormSq π f := doobMarkovOp_iterate_l2NormSq_le E k f
  have hcs : l2Inner π (-f) g ≤ l2Norm π (-f) * l2Norm π g :=
    l2Inner_le_l2Norm_mul π (-f) g
  have hneg_inner : l2Inner π (-f) g = -l2Inner π f g := by
    unfold l2Inner
    have hpt : (fun U => (-f) U * g U) = fun U => -(f U * g U) := by
      ext U; change (-f U) * g U = -(f U * g U); ring
    rw [hpt, integral_neg]
  have hneg_norm : l2Norm π (-f) = l2Norm π f := by
    unfold l2Norm l2NormSq
    congr 1; congr 1; ext U; change (-f U) ^ 2 = f U ^ 2; ring
  have hnorm_g : l2Norm π g ≤ l2Norm π f := by
    unfold l2Norm
    exact Real.sqrt_le_sqrt hcontr
  have hbound : -l2Inner π f g ≤ l2NormSq π f := by
    calc -l2Inner π f g = l2Inner π (-f) g := hneg_inner.symm
      _ ≤ l2Norm π (-f) * l2Norm π g := hcs
      _ = l2Norm π f * l2Norm π g := by rw [hneg_norm]
      _ ≤ l2Norm π f * l2Norm π f := mul_le_mul_of_nonneg_left hnorm_g (Real.sqrt_nonneg _)
      _ = l2NormSq π f := by unfold l2Norm; exact Real.mul_self_sqrt (l2NormSq_nonneg π f)
  have hdissip_eq : doobDissip E k f = l2NormSq π f - l2Inner π f g := by
    unfold doobDissip l2NormSq l2Inner
    have hpt : (fun U => f U * (f - g) U) = fun U => f U ^ 2 - f U * g U := by
      ext U; change f U * (f U - g U) = f U ^ 2 - f U * g U; ring
    have hmul_int : Integrable (fun U => f U * g U) π := (f * g).integrable π
    change ∫ U, f U * (f - g) U ∂π = _
    rw [hpt, integral_sub (memLp_boundedObs (μ := π) f).integrable_sq hmul_int]
  linarith

/-- **Tighter Upper Bound on `doobDissip E k f` under PSD `P^k`:**
Whenever `0 ≤ l2Inner π f ((doobMarkovOp E)^[k] f)`, `doobDissip E k f ≤ l2NormSq π f`. -/
theorem doobDissip_le_l2NormSq_of_psd (E : PrincipalEigenpair (spatialTorus3D L) β)
    (k : ℕ) (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D L)))
    (hpsd : 0 ≤ l2Inner (groundStateMeasure E) f ((doobMarkovOp E)^[k] f)) :
    doobDissip E k f ≤ l2NormSq (groundStateMeasure E) f := by
  let π := groundStateMeasure E
  let g := (doobMarkovOp E)^[k] f
  have hdissip_eq : doobDissip E k f = l2NormSq π f - l2Inner π f g := by
    unfold doobDissip l2NormSq l2Inner
    have hpt : (fun U => f U * (f - g) U) = fun U => f U ^ 2 - f U * g U := by
      ext U; change f U * (f U - g U) = f U ^ 2 - f U * g U; ring
    have hmul_int : Integrable (fun U => f U * g U) π := (f * g).integrable π
    change ∫ U, f U * (f - g) U ∂π = _
    rw [hpt, integral_sub (memLp_boundedObs (μ := π) f).integrable_sq hmul_int]
  linarith

variable {b₁ L' : ℕ} [NeZero b₁] [NeZero L']

/-- High-frequency `N`-link product observable on `FreeConfig b₁ L'`:
`productMode S χ u_free := ∏ e ∈ S, χ (u_free e)`. -/
def productMode (S : Finset (FreeEdge b₁ L')) (χ : SU2Mat → ℝ)
    (u_free : FreeConfig b₁ L') : ℝ :=
  ∏ e ∈ S, χ (u_free e)

/-- Exact `L²(freeHaar)` norm squared of `productMode S χ`: equals `1` whenever
`∫ (χ g)² ∂su2Haar = 1`. -/
theorem productMode_l2NormSq_freeHaar (S : Finset (FreeEdge b₁ L'))
    {χ : SU2Mat → ℝ} (hχ_sq : ∫ g, (χ g) ^ 2 ∂su2Haar = 1) :
    ∫ u_free, (productMode S χ u_free) ^ 2 ∂(freeHaar b₁ L') = 1 := by
  let factor : FreeEdge b₁ L' → SU2Mat → ℝ :=
    fun e g => if e ∈ S then (χ g) ^ 2 else 1
  have hpt : (fun u_free : FreeConfig b₁ L' => (productMode S χ u_free) ^ 2) =
      fun u_free => ∏ e : FreeEdge b₁ L', factor e (u_free e) := by
    ext u_free
    unfold productMode
    rw [← Finset.prod_pow]
    have hfilt : Finset.filter (fun e => e ∈ S) Finset.univ = S := by
      ext e; simp
    simp only [factor]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
  rw [hpt, freeHaar, MeasureTheory.integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_one fun e _ => ?_
  by_cases he : e ∈ S
  · simp [factor, he, hχ_sq]
  · simp [factor, he, probReal_univ]

/-- Exact single-coordinate Haar variance of `productMode S χ` at any `e_f ∈ S`:
`singleFreeHaarVar e_f (productMode S χ) u_free = (∏ e ∈ S.erase e_f, (χ (u_free e))²)`. -/
lemma productMode_singleFreeHaarVar (S : Finset (FreeEdge b₁ L'))
    {χ : SU2Mat → ℝ} (hχ_mean : ∫ g, χ g ∂su2Haar = 0)
    (hχ_sq : ∫ g, (χ g) ^ 2 ∂su2Haar = 1)
    {e_f : FreeEdge b₁ L'} (he_f : e_f ∈ S) (u_free : FreeConfig b₁ L') :
    singleFreeHaarVar e_f (productMode S χ) u_free =
      ∏ e ∈ S.erase e_f, (χ (u_free e)) ^ 2 := by
  let c : ℝ := ∏ e ∈ S.erase e_f, χ (u_free e)
  have hupd : ∀ g : SU2Mat,
      productMode S χ (Function.update u_free e_f g) = χ g * c := by
    intro g
    unfold productMode
    rw [← Finset.mul_prod_erase S _ he_f, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun e he => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  have hmean : ∫ g, productMode S χ (Function.update u_free e_f g) ∂su2Haar = 0 := by
    simp_rw [hupd]
    rw [integral_mul_const, hχ_mean, zero_mul]
  unfold singleFreeHaarVar centeredVar
  have hpt : (fun g => (productMode S χ (Function.update u_free e_f g) -
      ∫ y, productMode S χ (Function.update u_free e_f y) ∂su2Haar) ^ 2) =
      fun g => (χ g) ^ 2 * c ^ 2 := by
    ext g
    rw [hmean, hupd g, sub_zero, mul_pow]
  rw [hpt, integral_mul_const, hχ_sq, one_mul]
  dsimp [c]
  rw [← Finset.prod_pow]

/-- **Exact Unnormalized Single-Coordinate Haar Dirichlet Sum on `productMode S χ`:**
Equals `S.card` (while `‖productMode S χ‖²_{freeHaar} = 1`), growing linearly with `|S|`
up to `|FreeEdge b₁ L'| = 3 * (b₁ * L')³ - 3 * L'³`. -/
theorem unnormalized_haar_dirichlet_ge_card_on_productMode
    (S : Finset (FreeEdge b₁ L')) {χ : SU2Mat → ℝ}
    (hχ_mean : ∫ g, χ g ∂su2Haar = 0) (hχ_sq : ∫ g, (χ g) ^ 2 ∂su2Haar = 1) :
    (S.card : ℝ) ≤
      ∑ e_f : FreeEdge b₁ L',
        ∫ u_free, singleFreeHaarVar e_f (productMode S χ) u_free ∂(freeHaar b₁ L') := by
  have hterm : ∀ e_f ∈ S,
      ∫ u_free, singleFreeHaarVar e_f (productMode S χ) u_free ∂(freeHaar b₁ L') = 1 := by
    intro e_f he_f
    simp_rw [productMode_singleFreeHaarVar S hχ_mean hχ_sq he_f]
    have h := productMode_l2NormSq_freeHaar (b₁ := b₁) (L' := L') (S.erase e_f) hχ_sq
    simpa [productMode, Finset.prod_pow] using h
  calc (S.card : ℝ)
      = ∑ _e_f ∈ S, (1 : ℝ) := by simp
    _ = ∑ e_f ∈ S,
          ∫ u_free, singleFreeHaarVar e_f (productMode S χ) u_free ∂(freeHaar b₁ L') :=
          Finset.sum_congr rfl fun e_f he_f => (hterm e_f he_f).symm
    _ ≤ ∑ e_f : FreeEdge b₁ L',
          ∫ u_free, singleFreeHaarVar e_f (productMode S χ) u_free ∂(freeHaar b₁ L') :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => integral_nonneg fun _ => centeredVar_nonneg _ _

/-- **High-Frequency Obstruction Theorem:**
For ANY proposed `b₁`-independent comparison constant `C > 0` and ANY `L' ≥ 1`, there exists
`b₁ ≥ 1` (`NeZero b₁`) such that on `S = Finset.univ : Finset (FreeEdge b₁ L')` the
unnormalized single-coordinate Haar Dirichlet sum on `productMode S χ` strictly exceeds
`2 * C * ‖productMode S χ‖²_{freeHaar}` — proving that NO `b₁`-independent constant `C_Doob`
can bound the unnormalized single-coordinate sum by `C_Doob * (I - P^k)` as `b₁(a) ≈ ℓ / a → ∞`. -/
theorem highFreq_obstruction_unnormalized_sum_vs_bounded_dissip
    (L' : ℕ) [NeZero L'] {χ : SU2Mat → ℝ}
    (hχ_mean : ∫ g, χ g ∂su2Haar = 0) (hχ_sq : ∫ g, (χ g) ^ 2 ∂su2Haar = 1)
    (C : ℝ) :
    ∃ (b₁ : ℕ) (_ : NeZero b₁),
      2 * C * (∫ u_free, (productMode (b₁ := b₁) (L' := L') Finset.univ χ u_free) ^ 2
          ∂(freeHaar b₁ L')) <
        ∑ e_f : FreeEdge b₁ L',
          ∫ u_free, singleFreeHaarVar e_f (productMode Finset.univ χ) u_free ∂(freeHaar b₁ L') := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  let b₁ : ℕ := max 2 (N + 2)
  haveI : NeZero b₁ := ⟨by dsimp [b₁]; omega⟩
  refine ⟨b₁, inferInstance, ?_⟩
  rw [productMode_l2NormSq_freeHaar Finset.univ hχ_sq, mul_one]
  have hge := unnormalized_haar_dirichlet_ge_card_on_productMode (b₁ := b₁) (L' := L')
    Finset.univ hχ_mean hχ_sq
  have hcard_eq : (Finset.univ : Finset (FreeEdge b₁ L')).card = (fiberFreeEdges b₁ L').card := by
    rw [Finset.card_univ, Fintype.card_subtype]
    congr 1
    ext e
    simp [fiberFreeEdges]
  have hL'_ge : 1 ≤ L' := Nat.pos_of_ne_zero (NeZero.ne L')
  have hb₁_ge : N + 2 ≤ b₁ := le_max_right 2 (N + 2)
  have hcard_gt : N < (Finset.univ : Finset (FreeEdge b₁ L')).card := by
    rw [hcard_eq, fiberFreeEdges_card]
    have hpow : (b₁ * L') ^ 3 = b₁ ^ 3 * L' ^ 3 := Nat.mul_pow b₁ L' 3
    have hL3 : 1 ≤ L' ^ 3 := Nat.one_le_pow 3 L' hL'_ge
    have hb3 : b₁ ≤ b₁ ^ 3 := by
      calc b₁ = b₁ ^ 1 := (pow_one b₁).symm
        _ ≤ b₁ ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hge2 : 2 ≤ b₁ := le_max_left 2 (N + 2)
    have hdiff : 1 + N < 3 * (b₁ ^ 3 - 1) := by
      have : 2 * b₁ ≤ b₁ ^ 3 := by
        calc 2 * b₁ ≤ b₁ * b₁ := Nat.mul_le_mul_right b₁ hge2
          _ ≤ b₁ * b₁ * b₁ := Nat.le_mul_of_pos_right _ (by omega)
          _ = b₁ ^ 3 := by ring
      omega
    have hmul : 3 * (b₁ ^ 3 - 1) ≤ 3 * (b₁ * L') ^ 3 - 3 * L' ^ 3 := by
      rw [hpow]
      have : 3 * (b₁ ^ 3 - 1) * 1 ≤ 3 * (b₁ ^ 3 - 1) * L' ^ 3 :=
        Nat.mul_le_mul_left _ hL3
      have hrew : 3 * (b₁ ^ 3 * L' ^ 3) - 3 * L' ^ 3 = 3 * (b₁ ^ 3 - 1) * L' ^ 3 := by
        have h1 : 1 ≤ b₁ ^ 3 := Nat.one_le_pow 3 b₁ (by omega)
        zify [h1, show 3 * L' ^ 3 ≤ 3 * (b₁ ^ 3 * L' ^ 3) by nlinarith]
        ring
      linarith
    omega
  have hcast : (N : ℝ) < ((Finset.univ : Finset (FreeEdge b₁ L')).card : ℝ) :=
    Nat.cast_lt.mpr hcard_gt
  linarith

end HighFrequencyObstruction

-- ============================================================================
-- Section 2: Saturated Fibre Form `I - exp(-t H_fib)` & Exact Gap Transfer
-- ============================================================================

section SaturatedFibreForm

/-- **Saturated Fibre Form `Q_sat(t) = ⟨h, (I - exp(-t H_fib)) h⟩`:**
For a finite positive Borel spectral measure `μ_fib` of `H_fib ≥ 0` on `[0, ∞)` and time
parameter `t ≥ 0`:
`satFiberEnergy μ_fib t := ∫ λ in Ici 0, (1 - exp(-t * λ)) ∂μ_fib`. -/
def satFiberEnergy (μ_fib : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ l in Ici (0 : ℝ), (1 - Real.exp (-(t * l))) ∂μ_fib

lemma satFiberEnergy_nonneg (μ_fib : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ satFiberEnergy μ_fib t := by
  unfold satFiberEnergy
  refine setIntegral_nonneg measurableSet_Ici fun l hl => ?_
  have hexp : Real.exp (-(t * l)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hl0 : 0 ≤ l := mem_Ici.mp hl
    nlinarith
  linarith

lemma satFiberEnergy_eq_Ioi (μ_fib : Measure ℝ) [IsFiniteMeasure μ_fib] {t : ℝ} (ht : 0 ≤ t) :
    satFiberEnergy μ_fib t = ∫ l in Ioi (0 : ℝ), (1 - Real.exp (-(t * l))) ∂μ_fib := by
  unfold satFiberEnergy
  have hsplit : Ici (0 : ℝ) = ({(0 : ℝ)} : Set ℝ) ∪ Ioi (0 : ℝ) := by
    ext x; simp [le_iff_eq_or_lt, eq_comm]
  have hdisj : Disjoint ({(0 : ℝ)} : Set ℝ) (Ioi (0 : ℝ)) := by
    rw [Set.disjoint_singleton_left]; simp
  have hint : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Ici (0 : ℝ) →
      IntegrableOn (fun l => 1 - Real.exp (-(t * l))) A μ_fib := by
    intro A hAm hA
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ_fib A))
      (by fun_prop : Continuous (fun l => 1 - Real.exp (-(t * l)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with l hl
    have hl0 : 0 ≤ l := hA hl
    have hexp_le : Real.exp (-(t * l)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [Real.norm_of_nonneg (by linarith)]
    linarith [Real.exp_pos (-(t * l))]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
    (hint (measurableSet_singleton 0) (by simp))
    (hint measurableSet_Ioi Ioi_subset_Ici_self)]
  have hzero : ∫ l in ({(0 : ℝ)} : Set ℝ), (1 - Real.exp (-(t * l))) ∂μ_fib = 0 := by
    simp
  rw [hzero, zero_add]

/-- **Uniform High-Frequency Saturation (Eliminates the `|FreeEdge|` Blowup):**
For EVERY `t ≥ 0` and EVERY finite positive spectral measure `μ_fib`:
`satFiberEnergy μ_fib t ≤ (μ_fib (Ioi 0)).toReal`,
completely independent of `b₁(a)` and `L`. -/
theorem satFiberEnergy_le_centered_mass (μ_fib : Measure ℝ) [IsFiniteMeasure μ_fib]
    {t : ℝ} (ht : 0 ≤ t) :
    satFiberEnergy μ_fib t ≤ (μ_fib (Ioi (0 : ℝ))).toReal := by
  rw [satFiberEnergy_eq_Ioi μ_fib ht]
  have hint : IntegrableOn (fun l => 1 - Real.exp (-(t * l))) (Ioi (0 : ℝ)) μ_fib := by
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ_fib _))
      (by fun_prop : Continuous (fun l => 1 - Real.exp (-(t * l)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl0 : 0 ≤ l := le_of_lt hl
    have hexp_le : Real.exp (-(t * l)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [Real.norm_of_nonneg (by linarith)]
    linarith [Real.exp_pos (-(t * l))]
  calc ∫ l in Ioi (0 : ℝ), (1 - Real.exp (-(t * l))) ∂μ_fib
      ≤ ∫ _l in Ioi (0 : ℝ), (1 : ℝ) ∂μ_fib :=
          setIntegral_mono_on hint (integrableOn_const (hs := measure_ne_top μ_fib _))
            measurableSet_Ioi fun l _ => by linarith [Real.exp_pos (-(t * l))]
    _ = (μ_fib (Ioi (0 : ℝ))).toReal := by simp [Measure.real]

/-- **Exact Fibre-Gap Transfer to the Saturated Form:**
If `H_fib` has a genuine fibre spectral gap `γ_fib > 0` (`μ_fib (Ioo 0 γ_fib) = 0`), then for
EVERY `t ≥ 0`:
`(1 - exp(-t * γ_fib)) * (μ_fib (Ioi 0)).toReal ≤ satFiberEnergy μ_fib t`. -/
theorem satFiberEnergy_ge_of_fiber_gap (μ_fib : Measure ℝ) [IsFiniteMeasure μ_fib]
    {t γ_fib : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ_fib)
    (hgap : μ_fib (Ioo (0 : ℝ) γ_fib) = 0) :
    (1 - Real.exp (-(t * γ_fib))) * (μ_fib (Ioi (0 : ℝ))).toReal ≤ satFiberEnergy μ_fib t := by
  rw [satFiberEnergy_eq_Ioi μ_fib ht]
  have hsplit : Ioi (0 : ℝ) = Ioo (0 : ℝ) γ_fib ∪ Ici γ_fib := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    constructor
    · intro hx; by_cases h : x < γ_fib
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr (le_of_not_gt h)
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact lt_of_lt_of_le hγ hx
  have hdisj : Disjoint (Ioo (0 : ℝ) γ_fib) (Ici γ_fib) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_le_of_gt h1.2 h2
  have hmeas_eq : (μ_fib (Ioi (0 : ℝ))).toReal = (μ_fib (Ici γ_fib)).toReal := by
    rw [hsplit, measure_union hdisj measurableSet_Ici, hgap, zero_add]
  have hint : ∀ {A : Set ℝ}, MeasurableSet A → A ⊆ Ici (0 : ℝ) →
      IntegrableOn (fun l => 1 - Real.exp (-(t * l))) A μ_fib := by
    intro A hAm hA
    refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top μ_fib A))
      (by fun_prop : Continuous (fun l => 1 - Real.exp (-(t * l)))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hAm] with l hl
    have hl0 : 0 ≤ l := hA hl
    have hexp_le : Real.exp (-(t * l)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
    rw [Real.norm_of_nonneg (by linarith)]
    linarith [Real.exp_pos (-(t * l))]
  rw [hmeas_eq, hsplit, setIntegral_union hdisj measurableSet_Ici
    (hint measurableSet_Ioo (fun _ h => le_of_lt h.1))
    (hint measurableSet_Ici (fun _ h => le_trans hγ.le h))]
  have hzero : ∫ l in Ioo (0 : ℝ) γ_fib, (1 - Real.exp (-(t * l))) ∂μ_fib = 0 := by
    rw [Measure.restrict_eq_zero.mpr hgap, integral_zero_measure]
  rw [hzero, zero_add]
  calc (1 - Real.exp (-(t * γ_fib))) * (μ_fib (Ici γ_fib)).toReal
      = ∫ _l in Ici γ_fib, (1 - Real.exp (-(t * γ_fib))) ∂μ_fib := by
          simp [Measure.real, mul_comm]
    _ ≤ ∫ l in Ici γ_fib, (1 - Real.exp (-(t * l))) ∂μ_fib := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ_fib _))
            (hint measurableSet_Ici (fun _ h => le_trans hγ.le h)) measurableSet_Ici fun l hl => ?_
          have hexp : Real.exp (-(t * l)) ≤ Real.exp (-(t * γ_fib)) := by
            apply Real.exp_le_exp.mpr
            nlinarith [mem_Ici.mp hl]
          linarith

/-- **Explicit Random-Scan Update-Rate Rescaling:**
If `H_rand = (1 / N_free) H_fib` has gap `γ_rand = γ_fib / N_free` (`N_free > 0`), then
choosing `t_rand = N_free * t` preserves the exact saturation factor
`1 - exp(-t_rand * γ_rand) = 1 - exp(-t * γ_fib)`. -/
theorem satFiberEnergy_randomScan_rescaling {t γ_fib N_free : ℝ} (hN : N_free ≠ 0) :
    1 - Real.exp (-((N_free * t) * (γ_fib / N_free))) = 1 - Real.exp (-(t * γ_fib)) := by
  congr 2
  field_simp [hN]

end SaturatedFibreForm

-- ============================================================================
-- Section 3: Explicit Physical-Size Block, Coarse Good Event, and Direct
--            Operator Comparison to `doobDissip E (k a) f`
-- ============================================================================

section PhysicalScaleComparison

/-- Lattice block side `b(a) = max 1 ⌈ℓ / a⌉₊` for physical block side `ℓ > 0` and spacing `a > 0`. -/
def physBlockSide (ℓ a : ℝ) : ℕ := max 1 ⌈ℓ / a⌉₊

/-- Lattice time steps `k(a) = max 1 ⌈s / a⌉₊` for physical time `s > 0` and spacing `a > 0`. -/
def physTimeSteps (s a : ℝ) : ℕ := max 1 ⌈s / a⌉₊

lemma physBlockSide_ge_one (ℓ a : ℝ) : 1 ≤ physBlockSide ℓ a := le_max_left 1 _
lemma physTimeSteps_ge_one (s a : ℝ) : 1 ≤ physTimeSteps s a := le_max_left 1 _

instance neZero_physBlockSide (ℓ a : ℝ) : NeZero (physBlockSide ℓ a) :=
  ⟨Nat.pos_iff_ne_zero.mp (physBlockSide_ge_one ℓ a)⟩

/-- Explicit coarse plaquette good event on `spatialTorus3D L'`:
all coarse plaquettes satisfy `1 - halfReTr (plaqHolonomy W p) ≤ ε_c`. -/
def coarsePlaqGoodSet (L' : ℕ) [NeZero L'] (ε_c : ℝ) :
    Set (SpatialConfig (spatialTorus3D L')) :=
  {W | ∀ p : (spatialTorus3D L').Plaq,
    1 - halfReTr (plaqHolonomy (spatialTorus3D L') W p) ≤ ε_c}

lemma measurable_plaqHolonomy_slice (S : SpatialSlice) (p : S.Plaq) :
    Measurable (fun W : SpatialConfig S => plaqHolonomy S W p) :=
  measurable_plaqHolonomy S p

lemma measurableSet_coarsePlaqGoodSet (L' : ℕ) [NeZero L'] (ε_c : ℝ) :
    MeasurableSet (coarsePlaqGoodSet L' ε_c) := by
  have heq : coarsePlaqGoodSet L' ε_c =
      ⋂ p : (spatialTorus3D L').Plaq,
        {W : SpatialConfig (spatialTorus3D L') |
          1 - halfReTr (plaqHolonomy (spatialTorus3D L') W p) ≤ ε_c} := by
    ext W; simp [coarsePlaqGoodSet]
  rw [heq]
  refine MeasurableSet.iInter fun p => ?_
  have hm : Measurable (fun W : SpatialConfig (spatialTorus3D L') =>
      1 - halfReTr (plaqHolonomy (spatialTorus3D L') W p)) :=
    measurable_const.sub (continuous_halfReTr.measurable.comp
      (measurable_plaqHolonomy_slice (spatialTorus3D L') p))
  exact measurableSet_le hm measurable_const

/-- **Unconditional Fixed-Cutoff Saturated Fibre-to-Doob Operator Comparison:**
With `b₁ = physBlockSide ℓ a`, `k = physTimeSteps s a ≥ 1`, and `G_c = coarsePlaqGoodSet (b₂ * L₂) ε_c`,
if `μ_fib W` is the spectral measure of `H_fib` on `fiberCondLaw E W` with centered mass
`(μ_fib W (Ioi 0)).toReal = centeredVar (fiberCondLaw E W) h_W`, then for EVERY `t ≥ 0` and `β ≥ 0`:
`∫ W in G_c, satFiberEnergy (μ_fib W) t ∂(coarseMarginalLaw E) ≤ (1 / (1 - (1 - ε)^k)) * doobDissip E k f ≤ exp(24 * β * (b₁ * (b₂ * L₂))³) * doobDissip E k f`.
Zero high-frequency `|FreeEdge|` blowup; explicit cutoff loss `exp(24 β L³)` (baseline only). -/
theorem physicalScale_saturated_fiber_doeblin_comparison
    {b₂ L₂ : ℕ} [NeZero b₂] [NeZero L₂] {ℓ s a β ε_c t : ℝ}
    (hβ : 0 ≤ β) (ht : 0 ≤ t)
    (E : PrincipalEigenpair (spatialTorus3D (physBlockSide ℓ a * (b₂ * L₂))) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (physBlockSide ℓ a * (b₂ * L₂)))))
    (μ_fib : SpatialConfig (spatialTorus3D (b₂ * L₂)) → Measure ℝ)
    [∀ W, IsFiniteMeasure (μ_fib W)]
    (hμ_int : IntegrableOn (fun W => satFiberEnergy (μ_fib W) t)
      (coarsePlaqGoodSet (b₂ * L₂) ε_c) (coarseMarginalLaw E))
    (hvar_int : IntegrableOn (fun W =>
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free))))
      (coarsePlaqGoodSet (b₂ * L₂) ε_c) (coarseMarginalLaw E))
    (hμ_mass : ∀ W ∈ coarsePlaqGoodSet (b₂ * L₂) ε_c,
      (μ_fib W (Ioi (0 : ℝ))).toReal =
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free)))) :
    let b₁ := physBlockSide ℓ a
    let k := physTimeSteps s a
    let ε := Real.exp (-(24 * β * ((b₁ * (b₂ * L₂)) ^ 3 : ℝ)))
    (∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c, satFiberEnergy (μ_fib W) t ∂(coarseMarginalLaw E)) ≤
      (1 / (1 - (1 - ε) ^ k)) * doobDissip E k f ∧
    (1 / (1 - (1 - ε) ^ k)) * doobDissip E k f ≤
      Real.exp (24 * β * ((b₁ * (b₂ * L₂)) ^ 3 : ℝ)) * doobDissip E k f := by
  intro b₁ k ε
  have hG_c := measurableSet_coarsePlaqGoodSet (b₂ * L₂) ε_c
  have hsat_le : ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c, satFiberEnergy (μ_fib W) t
        ∂(coarseMarginalLaw E) ≤
      ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c,
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv b₁ (b₂ * L₂) (W, u_free)))
        ∂(coarseMarginalLaw E) := by
    refine setIntegral_mono_on hμ_int hvar_int hG_c fun W hW => ?_
    rw [← hμ_mass W hW]
    exact satFiberEnergy_le_centered_mass (μ_fib W) ht
  have hfluct_eq := firstScale_fluctuation_setIntegral_eq_avg_fiberCondVar E hG_c f
  have hdoeb := firstScale_increment_coercivity_doeblin_baseline hβ E (physTimeSteps_ge_one s a)
    ((spatialBlockMap b₁ (b₂ * L₂)) ⁻¹' coarsePlaqGoodSet (b₂ * L₂) ε_c) f
  refine ⟨hsat_le.trans ?_, hdoeb.2⟩
  rw [← hfluct_eq]
  exact hdoeb.1

/-- **Cutoff-Uniform Physical-Scale Coercivity Reduction via Saturated Fibre Form:**
Explicitly shows where `t`, the fibre gap `γ_fib` (and update-rate rescaling), and the
missing exceptional weight `Err_exc` enter:
if on `G_c = coarsePlaqGoodSet (b₂ * L₂) ε_c`:
1. Every good fibre `W ∈ G_c` has fibre spectral gap `μ_fib W (Ioo 0 γ_fib) = 0` with `t * γ_fib ≥ c₀ > 0`,
2. `∫ W in G_c, satFiberEnergy (μ_fib W) t ∂(coarseMarginalLaw E) ≤ C_sat * doobDissip E (physTimeSteps s a) f + Err_exc`,
then
`∫ W in G_c, centeredVar (fiberCondLaw E W) h_W ∂(coarseMarginalLaw E) ≤ (C_sat / (1 - exp(-c₀))) * doobDissip E (physTimeSteps s a) f + Err_exc / (1 - exp(-c₀))`. -/
theorem physicalScale_coercivity_of_saturated_fiber_gap_and_doob_cmp
    {b₂ L₂ : ℕ} [NeZero b₂] [NeZero L₂] {ℓ s a β ε_c t γ_fib c₀ C_sat Err_exc : ℝ}
    (ht : 0 ≤ t) (hγ : 0 < γ_fib) (hc₀ : 0 < c₀) (htγ : c₀ ≤ t * γ_fib)
    (E : PrincipalEigenpair (spatialTorus3D (physBlockSide ℓ a * (b₂ * L₂))) β)
    (f : BoundedMeasurableObs (SpatialConfig (spatialTorus3D (physBlockSide ℓ a * (b₂ * L₂)))))
    (μ_fib : SpatialConfig (spatialTorus3D (b₂ * L₂)) → Measure ℝ)
    [∀ W, IsFiniteMeasure (μ_fib W)]
    (hμ_int : IntegrableOn (fun W => satFiberEnergy (μ_fib W) t)
      (coarsePlaqGoodSet (b₂ * L₂) ε_c) (coarseMarginalLaw E))
    (hvar_int : IntegrableOn (fun W =>
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free))))
      (coarsePlaqGoodSet (b₂ * L₂) ε_c) (coarseMarginalLaw E))
    (hμ_mass : ∀ W ∈ coarsePlaqGoodSet (b₂ * L₂) ε_c,
      (μ_fib W (Ioi (0 : ℝ))).toReal =
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free))))
    (hgap : ∀ W ∈ coarsePlaqGoodSet (b₂ * L₂) ε_c, μ_fib W (Ioo (0 : ℝ) γ_fib) = 0)
    (hDoobCmp :
      ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c, satFiberEnergy (μ_fib W) t ∂(coarseMarginalLaw E) ≤
        C_sat * doobDissip E (physTimeSteps s a) f + Err_exc) :
    ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c,
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free)))
        ∂(coarseMarginalLaw E) ≤
      (C_sat / (1 - Real.exp (-c₀))) * doobDissip E (physTimeSteps s a) f +
        Err_exc / (1 - Real.exp (-c₀)) := by
  have hG_c := measurableSet_coarsePlaqGoodSet (b₂ * L₂) ε_c
  have hden_pos : 0 < 1 - Real.exp (-c₀) := by
    have : Real.exp (-c₀) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hmon : 1 - Real.exp (-c₀) ≤ 1 - Real.exp (-(t * γ_fib)) := by
    have : Real.exp (-(t * γ_fib)) ≤ Real.exp (-c₀) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hpt : ∀ W ∈ coarsePlaqGoodSet (b₂ * L₂) ε_c,
      (1 - Real.exp (-c₀)) *
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free))) ≤
        satFiberEnergy (μ_fib W) t := by
    intro W hW
    have h1 := satFiberEnergy_ge_of_fiber_gap (μ_fib W) ht hγ (hgap W hW)
    rw [hμ_mass W hW] at h1
    have h2 : (1 - Real.exp (-c₀)) *
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free))) ≤
        (1 - Real.exp (-(t * γ_fib))) *
          centeredVar (fiberCondLaw E W)
            (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free))) :=
      mul_le_mul_of_nonneg_right hmon (centeredVar_nonneg _ _)
    exact h2.trans h1
  have hint_le : (1 - Real.exp (-c₀)) *
      ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c,
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free)))
        ∂(coarseMarginalLaw E) ≤
      ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c, satFiberEnergy (μ_fib W) t ∂(coarseMarginalLaw E) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hvar_int.const_mul _) hμ_int hG_c hpt
  have hcomb : (1 - Real.exp (-c₀)) *
      ∫ W in coarsePlaqGoodSet (b₂ * L₂) ε_c,
        centeredVar (fiberCondLaw E W)
          (fun u_free => f (fiberCoordEquiv (physBlockSide ℓ a) (b₂ * L₂) (W, u_free)))
        ∂(coarseMarginalLaw E) ≤
      C_sat * doobDissip E (physTimeSteps s a) f + Err_exc :=
    hint_le.trans hDoobCmp
  have hrew : (C_sat / (1 - Real.exp (-c₀))) * doobDissip E (physTimeSteps s a) f +
      Err_exc / (1 - Real.exp (-c₀)) =
      (C_sat * doobDissip E (physTimeSteps s a) f + Err_exc) / (1 - Real.exp (-c₀)) := by
    field_simp [hden_pos.ne']
  rw [hrew, le_div_iff₀ hden_pos]
  linarith

end PhysicalScaleComparison

#print axioms doobDissip_le_two_mul_l2NormSq
#print axioms doobDissip_le_l2NormSq_of_psd
#print axioms productMode_l2NormSq_freeHaar
#print axioms unnormalized_haar_dirichlet_ge_card_on_productMode
#print axioms highFreq_obstruction_unnormalized_sum_vs_bounded_dissip
#print axioms satFiberEnergy_le_centered_mass
#print axioms satFiberEnergy_ge_of_fiber_gap
#print axioms satFiberEnergy_randomScan_rescaling
#print axioms measurableSet_coarsePlaqGoodSet
#print axioms physicalScale_saturated_fiber_doeblin_comparison
#print axioms physicalScale_coercivity_of_saturated_fiber_gap_and_doob_cmp

end

end MathIR.YM.SU2FiberEnergyToDoobSaturation
