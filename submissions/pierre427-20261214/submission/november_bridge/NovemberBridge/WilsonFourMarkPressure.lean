import Mathlib.Analysis.MeanInequalities
import NovemberBridge.WilsonComplexSlabThermalDecrement

/-!
# Four-mark control of the Wilson outgoing decrement

Cauchy--Schwarz separates the bare excited trace from the diagonal square
of the marked transfer. The four-slab reflected chain bounds that square.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.WilsonFourMarkPressure

open MeasureTheory
open scoped RealInnerProductSpace ENNReal
open ReflectedSlabTransferTrace WilsonThermalTransitionWindow
open WilsonComplexSlabThermalDecrement
open MathIR.YM.OsterwalderSeiler MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.CanonicalTransferOperatorVacuum MathIR.YM.SU2PhysicalTransferOperatorTrace
open MathIR.YM.PhysicalWilsonTransferOperator

private abbrev SliceL2 (S : SpatialSlice) := Lp ℝ 2 (sliceHaar S)

section Spectral

variable {ι : Type} [DecidableEq ι] (D : SpectralPairData ι)

private theorem outerExcitedSummable {p : ℕ} (hp : 2 ≤ p) (q : ℕ) :
    Summable (fun i => if i = D.i₀ then 0 else D.ρ i ^ p * D.exRow q i) :=
  D.summable_ite (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
    (((D.summable_pow hp).mul_right D.B).of_nonneg_of_le
      (fun i => mul_nonneg (D.pow_nonneg' i _) (D.exRow_nonneg q i))
      (fun i => mul_le_mul_of_nonneg_left (D.exRow_le q i) (D.pow_nonneg' i _)))

/-- The diagonal square carries the two positive marked factors at their
original outgoing lag, with the incoming lag available for redistribution. -/
def diagonalSquare (n q : ℕ) : ℝ :=
  ∑' i, D.ρ i ^ n * (D.inner q i)^2

private theorem diagonalSquareSummable {n : ℕ} (hn : 2 ≤ n) (q : ℕ) :
    Summable (fun i => D.ρ i ^ n * (D.inner q i)^2) :=
  ((D.summable_pow hn).mul_right (D.B^2)).of_nonneg_of_le
    (fun i => mul_nonneg (D.pow_nonneg' i _) (sq_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (D.inner_nonneg q i) (D.inner_le q i) 2) (D.pow_nonneg' i _))

theorem bss_le_excSqrt_mul_diagonalSquareSqrt {r n p : ℕ}
    (hr : 2 ≤ r) (hn : 2 ≤ n) (hp : r+n = 2*p) (q : ℕ) :
    D.bss p q ≤ Real.sqrt (D.exc r) * Real.sqrt (diagonalSquare D n q) := by
  let u (i : ι) : ℝ := if i = D.i₀ then 0 else Real.sqrt (D.ρ i ^ r)
  let v (i : ι) : ℝ := Real.sqrt (D.ρ i ^ n) * D.inner q i
  have huw (i : ι) : u i ^ 2 = if i = D.i₀ then 0 else D.ρ i ^ r := by
    by_cases hi : i = D.i₀ <;> simp [u, hi, Real.sq_sqrt (D.pow_nonneg' i _)]
  have hvw (i : ι) : v i ^ 2 = D.ρ i ^ n * (D.inner q i)^2 := by
    rw [show v i = _ from rfl, mul_pow, Real.sq_sqrt (D.pow_nonneg' i _)]
  have hu := (D.summable_ite (fun i => D.pow_nonneg' i r)
    (D.summable_pow hr)).congr (fun i => (huw i).symm)
  have hv := (diagonalSquareSummable D hn q).congr (fun i => (hvw i).symm)
  have hu₀ (i : ι) : 0 ≤ u i := D.ite_nonneg (fun _ => Real.sqrt_nonneg _) i
  have hv₀ (i : ι) : 0 ≤ v i := mul_nonneg (Real.sqrt_nonneg _) (D.inner_nonneg q i)
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hu₀ hv₀
    (show Summable (fun i => u i ^ (2 : ℝ)) from by simpa [Real.rpow_natCast] using hu)
    (show Summable (fun i => v i ^ (2 : ℝ)) from by simpa [Real.rpow_natCast] using hv)
  rw [show (∑' i, (u i)^(2 : ℝ)) = D.exc r by
      unfold SpectralPairData.exc
      apply tsum_congr
      intro i
      exact (Real.rpow_natCast _ 2).trans (huw i)] at h
  rw [show (∑' i, (v i)^(2 : ℝ)) = diagonalSquare D n q by
      unfold diagonalSquare
      apply tsum_congr
      intro i
      exact (Real.rpow_natCast _ 2).trans (hvw i)] at h
  have cmp : D.bss p q ≤ ∑' i, u i * v i := by
    refine (outerExcitedSummable D (by omega : 2 ≤ p) q).tsum_le_tsum ?_ h.1
    intro i
    by_cases hi : i = D.i₀
    · simp [u, hi]
    · simp only [u, v, if_neg hi, ← mul_assoc]
      rw [← Real.sqrt_mul (D.pow_nonneg' i _), ← pow_add, hp,
        show 2*p = p*2 by omega, pow_mul, Real.sqrt_sq (D.pow_nonneg' i _)]
      exact mul_le_mul_of_nonneg_left (D.exRow_le_inner q i) (D.pow_nonneg' i _)
  exact cmp.trans (by simpa only [← Real.sqrt_eq_rpow] using h.2)

end Spectral

section Wilson

variable (l : ℕ+) {β : ℝ} (hβ : 0 ≤ β) {w : ℕ}
local notation "S" => NovSpatialTorus l
local notation "Z" => normPartition l hβ

/-- A reflected pair followed by another reflected pair, with an unmarked
positive gap between the pairs. -/
def fourMarkChain (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    (q h : ℕ) : SlabChain S :=
  .cons (reflectSlabMark S M) hM.reflect q <|
    .cons M hM h <| .cons (reflectSlabMark S M) hM.reflect q <| .single M hM

theorem fourMarkChain_span (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M) (q h : ℕ) :
    (fourMarkChain l M hM q h).span = 4*w+2*q+h := by
  simp only [fourMarkChain, SlabChain.span]
  omega

/-- The four-mark envelope is the measured product on the original cubic
Wilson law, with its original partition normalization. -/
def nativeFourMark (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M) (q h : ℕ)
    (hfit : 4*w+2*q+h < l.val) : ℝ :=
  ∫ U, (fourMarkChain l M hM q h).evalTime3 l 0
      (by rw [zero_add, fourMarkChain_span]; exact hfit) U ∂(YM.Wilson.law NovSUtwo l β)

private theorem physPow_inner_comm (S₀ : SpatialSlice) (β₀ : ℝ) (k : ℕ)
    (x y : physSubspace S₀) :
    ⟪((physTransferOpL2 S₀ β₀)^k) x, y⟫ = ⟪x, ((physTransferOpL2 S₀ β₀)^k) y⟫ := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    calc
      _ = ⟪((physTransferOpL2 S₀ β₀)^k) (physTransferOpL2 S₀ β₀ x), y⟫ := by
        rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      _ = ⟪physTransferOpL2 S₀ β₀ x, ((physTransferOpL2 S₀ β₀)^k) y⟫ := ih _ _
      _ = _ := by
        rw [physTransferOpL2_selfAdjoint, pow_succ', ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 150000 in
/-- The diagonal square behind Cauchy--Schwarz is bounded by the actual
four-mark Wilson cylinder with a freely chosen interior gap. -/
theorem diagonalSquare_div_le_nativeFourMark (hl : 3 ≤ l.val)
    (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    {q h n : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hfit : 4*w+2*q+h+2 ≤ l.val)
    (hn : n + 4*w+2*q = l.val) :
    diagonalSquare (unitCapSpecData l hβ M hM) n q / Z l.val ≤
      nativeFourMark l (β := β) M hM q h (by omega) := by
  let D := unitCapSpecData l hβ M hM
  let C := fourMarkChain l M hM q h
  let m := l.val - C.span
  let R := physEigenval S hβ 0
  let eig (i : physPosIdx S hβ) := physEigenval S hβ i.1
  let e (i : physPosIdx S hβ) := physEigenvec S hβ i.1
  let A := slabMarkPhysOp S β M hM
  let Aθ := slabMarkPhysOp S β (reflectSlabMark S M) hM.reflect
  let T := physTransferOpL2 S β
  let X := Aθ ∘L (T^q) ∘L A
  let Y := C.opL2 β
  let Y₀ := X ∘L (T^h) ∘L X
  have hspan : C.span = 4*w+2*q+h := fourMarkChain_span l M hM q h
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hmhn : m+h = n := by dsimp [m]; omega
  have hn₁ : 2 ≤ n := by omega
  have hR : 0 < R := physEigenval_zero_pos l hβ
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hY (v : physSubspace S) : Y (v : SliceL2 S) = (Y₀ v : SliceL2 S) := by
    simp only [Y, Y₀, X, T, A, Aθ, C, fourMarkChain, SlabChain.opL2,
      ContinuousLinearMap.comp_apply, slabMarkPhysOp_apply_coe, physTransferOpL2_pow_coe]
  have hX (x y : physSubspace S) : ⟪X x, y⟫ = ⟪x, X y⟫ := by
    change ⟪Aθ ((T^q) (A x)), y⟫ = ⟪x, Aθ ((T^q) (A y))⟫
    calc
      _ = ⟪(T^q) (A x), A y⟫ := slabMarkPhysOp_adjoint S β M hM _ _
      _ = ⟪A x, (T^q) (A y)⟫ := physPow_inner_comm S β q _ _
      _ = ⟪Aθ ((T^q) (A y)), x⟫ := by
        rw [slabMarkPhysOp_adjoint S β M hM, real_inner_comm]
      _ = _ := real_inner_comm _ _
  have hdiag (i : physPosIdx S hβ) :
      ⟪e i, X (e i)⟫ / R^(2*w+q) = D.inner q i := by
    have hraw := reflectedSlab_inner_spectral S hβ M hM hq i
    have hraw' : ⟪e i, X (e i)⟫ = ∑' j, eig j^q * ⟪e j, A (e i)⟫^2 := by
      simpa only [e, eig, X, A, Aθ, T, ContinuousLinearMap.comp_apply, Submodule.coe_inner,
        slabMarkPhysOp_apply_coe, physTransferOpL2_pow_coe] using hraw
    rw [hraw', ← tsum_div_const]
    unfold SpectralPairData.inner
    apply tsum_congr
    intro j
    change eig j^q * ⟪e j, A (e i)⟫^2 / R^(2*w+q) =
      (eig j/R)^q * (⟪e j, A (e i)⟫^2/R^(2*w))
    rw [div_pow, pow_add, mul_div_mul_comm]
    ring
  let raw (i : physPosIdx S hβ) : ℝ := ⟪e i, Y₀ (e i)⟫
  have hraw (i : physPosIdx S hβ) :
      eig i^h * ⟪e i, X (e i)⟫^2 ≤ raw i := by
    unfold raw
    change _ ≤ ⟪e i, X ((T^h) (X (e i)))⟫
    rw [← hX (e i) ((T^h) (X (e i)))]
    change _ ≤ ⟪X (e i), ((physTransferOpL2 S β)^h) (X (e i))⟫
    rw [physTransferOpL2_pow_inner_spectral hβ hh]
    let f (j : physPosIdx S hβ) := eig j^h * ⟪e j, X (e i)⟫^2
    change f i ≤ ∑' j, f j
    have heig := physTransferOpL2_spectral S hβ
    have hsum : Summable (fun j : physPosIdx S hβ => ⟪e j, X (e i)⟫^2) := by
      simpa only [e, Real.norm_eq_abs, sq_abs] using
        heig.2.2.2.2.1.inner_products_summable (X (e i))
    have hf₀ (j) : 0 ≤ f j := mul_nonneg (pow_nonneg j.2.le _) (sq_nonneg _)
    have hf : Summable f := by
      refine (hsum.mul_left (R^h)).of_nonneg_of_le hf₀ ?_
      intro j
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (heig.1 j.1) (heig.2.2.1 (Nat.zero_le j.1)) _) (sq_nonneg _)
    exact hf.le_tsum i (fun j _ => hf₀ j)
  have hraw₀ (i : physPosIdx S hβ) : 0 ≤ raw i :=
    (mul_nonneg (pow_nonneg i.2.le _) (sq_nonneg _)).trans (hraw i)
  have hrawBound (i : physPosIdx S hβ) : raw i ≤ ‖Y₀‖ := by
    have hi : ‖e i‖ = 1 := (physTransferOpL2_spectral S hβ).2.2.2.2.1.1 i
    calc
      raw i ≤ ‖e i‖ * ‖Y₀ (e i)‖ := real_inner_le_norm _ _
      _ ≤ ‖e i‖ * (‖Y₀‖ * ‖e i‖) :=
        mul_le_mul_of_nonneg_left (Y₀.le_opNorm (e i)) (norm_nonneg _)
      _ = ‖Y₀‖ := by rw [hi, one_mul, mul_one]
  have hpows (t : ℕ) (i : physPosIdx S hβ) : eig i^t = R^t * D.ρ i^t := by
    change eig i^t = R^t * (eig i/R)^t
    rw [← mul_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  let W (i : physPosIdx S hβ) := eig i^m * raw i / R^l.val
  have hW : Summable W := by
    refine (((D.summable_pow hm).mul_left (R^m)).mul_right ‖Y₀‖).div_const
      (R^l.val) |>.of_nonneg_of_le
      (fun i => div_nonneg (mul_nonneg (pow_nonneg i.2.le _) (hraw₀ i)) (pow_nonneg hR.le _)) ?_
    intro i
    change W i ≤ R^m * D.ρ i^m * ‖Y₀‖ / R^l.val
    unfold W
    rw [hpows]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrawBound i) (mul_nonneg (pow_nonneg hR.le _) (D.pow_nonneg' i _)))
      (pow_nonneg hR.le _)
  have hmajor (i : physPosIdx S hβ) : D.ρ i^n * (D.inner q i)^2 ≤ W i := by
    calc
      _ = eig i^m * (eig i^h * ⟪e i, X (e i)⟫^2) / R^l.val := by
        change (eig i / R)^n * (D.inner q i)^2 = _
        rw [← hdiag, div_pow, div_pow, ← mul_div_mul_comm, ← pow_mul, ← pow_add,
          show n + (2*w+q)*2 = l.val by omega, ← hmhn, pow_add]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hraw i) (pow_nonneg i.2.le _)) (pow_nonneg hR.le _)
  have hdiagMajor : diagonalSquare D n q ≤ ∑' i, W i :=
    (diagonalSquareSummable D hn₁ q).tsum_le_tsum hmajor hW
  have hsum : ∀ {ι : Type} (b : HilbertBasis ι ℝ (SliceL2 S)),
      Summable (fun i => |⟪b i, (gaugeProjL2 S ∘L Y ∘L ((transferOpL2 S β)^m)) (b i)⟫|) :=
    fun b => (C.periodicIntegral_eq_physTrace S β l.val hl (by omega) b).1
  obtain ⟨ι, b, hnum, hden⟩ := physTrace_eq_tsum_physPosIdx hβ (by omega : 1 ≤ m) Y
    (fun v => by rw [hY]; exact (Y₀ v).2) hsum
  have hNative : nativeFourMark l (β := β) M hM q h (by omega) =
      (∑' i, W i) / Z l.val := by
    unfold nativeFourMark
    rw [novWilsonLaw_time3_multiSlab_eq_physTrace_ratio l hl β 0 C (by omega) b,
      hnum, hden l.val (by omega)]
    simp only [hY, ← Submodule.coe_inner]
    have hden' : (∑' i, eig i^l.val) = R^l.val * Z l.val := by
      unfold normPartition
      rw [← tsum_mul_left]
      exact tsum_congr (hpows _)
    change (∑' i, eig i^m * raw i) / (∑' i, eig i^l.val) =
      (∑' i, eig i^m * raw i / R^l.val) / Z l.val
    rw [tsum_div_const, hden', div_div]
  rw [hNative]
  exact div_le_div_of_nonneg_right hdiagMajor (tsum_nonneg (fun i => D.pow_nonneg' i _))

private theorem bss_div_le_nativeFourMark (hl : 3 ≤ l.val)
    (M : BoundedSlabMark S w) (hM : IsSlabGaugeInvariant S M)
    {q h n p : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h) (hfit : 4*w+2*q+h+2 ≤ l.val)
    (hn : n + 4*w+2*q = l.val) (hp : l.val+n = 2*p) :
    (unitCapSpecData l hβ M hM).bss p q / Z l.val ≤
      Real.sqrt (1 - (Z l.val)⁻¹) * Real.sqrt (nativeFourMark l (β := β) M hM q h (by omega)) := by
  let D := unitCapSpecData l hβ M hM
  let z := Z l.val
  have hz : 0 < z := zero_lt_one.trans_le
    (WilsonMeshFirstThermalPressure.one_le_normPartition_at l hβ (by omega))
  have hex : D.exc l.val = z-1 := by
    have hsum := (D.summable_pow (by omega : 2 ≤ l.val)).tsum_eq_add_tsum_ite D.i₀
    change z = D.ρ D.i₀^l.val + D.exc l.val at hsum
    rw [D.ρ_i₀, one_pow] at hsum
    linarith
  have hscale : Real.sqrt (D.exc l.val) * Real.sqrt (diagonalSquare D n q) / z =
      Real.sqrt (1-z⁻¹) * Real.sqrt (diagonalSquare D n q / z) := by
    have hfrac : D.exc l.val / z = 1-z⁻¹ := by
      rw [hex, sub_div, div_self hz.ne', one_div]
    rw [← hfrac, Real.sqrt_div' _ hz.le, Real.sqrt_div' _ hz.le, div_mul_div_comm,
      Real.mul_self_sqrt hz.le]
  change D.bss p q / z ≤ _
  refine ((div_le_div_of_nonneg_right
    (bss_le_excSqrt_mul_diagonalSquareSqrt D (by omega) (by omega) hp q) hz.le).trans_eq hscale).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (diagonalSquare_div_le_nativeFourMark l hβ hl M hM hq hh hfit hn))
    (Real.sqrt_nonneg _)

/-- The excited reference in the Young curvature bound is itself paid by
the same two positive four-mark returns on the same Wilson cylinder. -/
theorem complexThermalReference_le_nativeFourMark (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hfit : 4*w+2*q+h+2 ≤ l.val) :
    complexThermalReference l hβ F q ≤
      Real.sqrt (1 - (Z l.val)⁻¹) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) := by
  let p := l.val-2*w-q
  let n := l.val-4*w-2*q
  have hn : n + 4*w+2*q = l.val := by dsimp [n]; omega
  have hp : l.val+n = 2*p := by dsimp [n, p]; omega
  unfold complexThermalReference
  rw [add_div, mul_add]
  exact add_le_add
    (bss_div_le_nativeFourMark l hβ hl F.rePart F.re_gaugeInvariant hq hh hfit hn hp)
    (bss_div_le_nativeFourMark l hβ hl F.imPart F.im_gaugeInvariant hq hh hfit hn hp)

/-- The corrected outgoing loss of the actual complex Wilson mark is paid
by the bare excited trace fraction and two native four-mark measurements.
The mark bounds do not occur in the estimate. All three measurements
use the original period and partition. -/
theorem complexOutgoingThermalDecrement_le_nativeFourMark (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hfit : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt (1 - (Z l.val)⁻¹) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) := by
  let p := l.val-2*w-q
  let n := l.val-4*w-2*q
  have hn : n + 4*w+2*q = l.val := by dsimp [n]; omega
  have hp : l.val+n = 2*p := by dsimp [n, p]; omega
  have hp₂ : 2 ≤ p := by dsimp [p]; omega
  have hRe := bss_div_le_nativeFourMark l hβ hl F.rePart F.re_gaugeInvariant hq hh hfit hn hp
  have hIm := bss_div_le_nativeFourMark l hβ hl F.imPart F.im_gaugeInvariant hq hh hfit hn hp
  change complexOutgoingThermalDecrement l hβ F p q d ≤ _
  rw [complexOutgoingThermalDecrement_eq_excited l hβ F hp₂ q d, add_div, mul_add]
  apply add_le_add
  · refine (div_le_div_of_nonneg_right ?_ (zero_le_one.trans
      (WilsonMeshFirstThermalPressure.one_le_normPartition_at l hβ (by omega)))).trans hRe
    exact sub_le_self _ ((unitCapSpecData l hβ F.rePart F.re_gaugeInvariant).bss_nonneg p _)
  · refine (div_le_div_of_nonneg_right ?_ (zero_le_one.trans
      (WilsonMeshFirstThermalPressure.one_le_normPartition_at l hβ (by omega)))).trans hIm
    exact sub_le_self _ ((unitCapSpecData l hβ F.imPart F.im_gaugeInvariant).bss_nonneg p _)

/-- The same estimate with a bare periodic-partition input at periods
`L` and `2L`, eliminating the principal eigenvalue from the right side. -/
theorem complexOutgoingThermalDecrement_le_nativeFourMark_purity (hl : 3 ≤ l.val)
    (F : ComplexSlabMark S w) {q d h : ℕ} (hq : 1 ≤ q) (hh : 1 ≤ h)
    (hfit : 4*w+2*q+h+2 ≤ l.val) :
    complexOutgoingThermalDecrement l hβ F (l.val-2*w-q) q d ≤
      Real.sqrt ((WilsonMeshFirstThermalPressure.cylinderPurity l (β := β) l)⁻¹ - 1) *
        (Real.sqrt (nativeFourMark l (β := β) F.rePart F.re_gaugeInvariant q h (by omega)) +
         Real.sqrt (nativeFourMark l (β := β) F.imPart F.im_gaugeInvariant q h (by omega))) := by
  have hz := WilsonMeshFirstThermalPressure.one_le_normPartition_at l hβ (by omega : 2 ≤ l.val)
  have hz₀ : 0 < Z l.val := zero_lt_one.trans_le hz
  have hPur := WilsonMeshFirstThermalPressure.normPartition_le_invCylinderPurity l hβ l (by omega)
  have hf : 1 - (Z l.val)⁻¹ ≤
      (WilsonMeshFirstThermalPressure.cylinderPurity l (β := β) l)⁻¹ - 1 := by
    calc
      _ = (Z l.val-1)/Z l.val := by rw [sub_div, div_self hz₀.ne', one_div]
      _ ≤ _ := (div_le_self (sub_nonneg.mpr hz) hz).trans (sub_le_sub_right hPur 1)
  exact (complexOutgoingThermalDecrement_le_nativeFourMark l hβ hl F hq hh hfit).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hf) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

end Wilson

end NovemberBridge.WilsonFourMarkPressure

#print axioms NovemberBridge.WilsonFourMarkPressure.complexOutgoingThermalDecrement_le_nativeFourMark_purity
