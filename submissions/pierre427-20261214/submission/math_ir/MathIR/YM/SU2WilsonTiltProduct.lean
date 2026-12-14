import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import MathIR.YM.SU2WilsonCharacterConvolution

/-!
# Haar density of a finite product of central Wilson tilts

All densities are taken with respect to the same probability Haar on the
unit-quaternion Wilson group. The tilt list is nonempty.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2WilsonTiltProduct

open MeasureTheory
open scoped ENNReal
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2WeylCharacter
open MathIR.YM.SU2MultiPlaquetteHaarPolymer
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2WilsonCharacterConvolution
open MathIR.YM.SU2WilsonPathFourierBudget
open MathIR.YM.SU2AxialBlockingFiberConvolution (haarConv)

def tiltDensity (z : ℝ) (u : SU2) : ℝ :=
  Real.exp (z * SU2.halfTr u) / wilsonCharCoeff z 0

def tiltLaw (z : ℝ) : Measure SU2 :=
  su2Haar.withDensity (fun u => ENNReal.ofReal (tiltDensity z u))

def productDensity : ℝ → List ℝ → SU2 → ℝ
  | z, [], u => tiltDensity z u
  | z, w :: ws, u => ∫ x, tiltDensity z x * productDensity w ws (x⁻¹ * u) ∂su2Haar

def productLaw : ℝ → List ℝ → Measure SU2
  | z, [] => tiltLaw z
  | z, w :: ws => tiltLaw z ∗ₘ productLaw w ws

def readoutRate (β : ℝ) : ℝ := 4 * β / (1 + 4 * β)

theorem readoutRate_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ readoutRate β := by
  unfold readoutRate
  positivity

theorem readoutRate_lt_one {β : ℝ} (hβ : 0 ≤ β) : readoutRate β < 1 := by
  unfold readoutRate
  rw [div_lt_one (by positivity)]
  linarith

private theorem summable_spinMajorant {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * r ^ n) := by
  have h : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 h
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h0 := summable_geometric_of_norm_lt_one h
  refine ((h2.add (h1.mul_left (2 : ℝ))).add h0).congr fun n => ?_
  simp only [pow_one]
  ring

private theorem charRatioBounds {β z : ℝ} (hβ : 0 ≤ β) (hz : 0 ≤ z ∧ z ≤ 6 * β)
    (n : ℕ) : 0 ≤ wilsonCharRatio z n ∧ wilsonCharRatio z n ≤ readoutRate β ^ n :=
  ⟨SU2AllOrderCharacterDecay.wilsonCharRatio_nonneg hz.1 n,
    wilsonCharRatio_le_mul_cap_pow n hβ hz.1 hz.2⟩

theorem coefficientProduct_bound {β : ℝ} (hβ : 0 ≤ β) (zs : List ℝ)
    (hzs : ∀ z ∈ zs, 0 ≤ z ∧ z ≤ 6 * β) (n : ℕ) :
    0 ≤ (zs.map fun z => wilsonCharRatio z n).prod ∧
      (zs.map fun z => wilsonCharRatio z n).prod ≤ (readoutRate β ^ zs.length) ^ n := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have hz := charRatioBounds hβ (hzs z (by simp)) n
    have ht := ih fun w hw => hzs w (by simp [hw])
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ' (readoutRate β), mul_pow]
    exact ⟨mul_nonneg hz.1 ht.1, mul_le_mul hz.2 ht.2 ht.1 (pow_nonneg (readoutRate_nonneg hβ) _)⟩

/-- The central character coefficient, including the representation dimension. -/
def productCoeff (zs : List ℝ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (zs.map fun z => wilsonCharRatio z n).prod

private theorem productCoeff_mul_char_le {β : ℝ} (hβ : 0 ≤ β) (zs : List ℝ)
    (hzs : ∀ z ∈ zs, 0 ≤ z ∧ z ≤ 6 * β) (n : ℕ) (u : SU2) :
    |productCoeff zs n * su2CharOnSU2 n u| ≤
      (n + 1 : ℝ) ^ 2 * (readoutRate β ^ zs.length) ^ n := by
  have hx := coefficientProduct_bound hβ zs hzs n
  have hn : 0 ≤ (n + 1 : ℝ) := by positivity
  rw [productCoeff, abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hx.1]
  calc
    _ ≤ ((n + 1 : ℝ) * (readoutRate β ^ zs.length) ^ n) * (n + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx.2 hn) (abs_su2CharOnSU2_le n u)
        (abs_nonneg _) (mul_nonneg hn (pow_nonneg (pow_nonneg (readoutRate_nonneg hβ) _) _))
    _ = _ := by ring

private theorem summable_productMajorant {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (zs : List ℝ) :
    Summable (fun n : ℕ => (n + 1 : ℝ) ^ 2 * (readoutRate β ^ (z :: zs).length) ^ n) :=
  summable_spinMajorant (pow_nonneg (readoutRate_nonneg hβ) _)
    (pow_lt_one₀ (readoutRate_nonneg hβ) (readoutRate_lt_one hβ) (by simp))

/-- Exact character expansion of the normalized product of central tilts. -/
theorem productDensity_hasSum {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (zs : List ℝ)
    (hzs : ∀ w ∈ z :: zs, 0 ≤ w ∧ w ≤ 6 * β) (u : SU2) :
    HasSum (fun n => productCoeff (z :: zs) n * su2CharOnSU2 n u) (productDensity z zs u) := by
  induction zs generalizing z u with
  | nil =>
    simpa [productDensity, tiltDensity, productCoeff, plaqSpinCoeff] using
      wilson_exp_halfTr_div_c0_hasSum z u
  | cons w ws ih =>
    have hw (t : ℝ) (ht : t ∈ w :: ws) := hzs t (List.mem_cons_of_mem _ ht)
    have hz (t : ℝ) (ht : t ∈ [z]) := hzs t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht)))
    have hconv := haarConv_wilsonCharacterSeries
      (f := fun x => (tiltDensity z x : ℂ)) (g := fun x => (productDensity w ws x : ℂ))
      (fun n => (productCoeff [z] n : ℂ)) (fun n => (productCoeff (w :: ws) n : ℂ))
      (fun x => by simpa [tiltDensity, productCoeff, plaqSpinCoeff, ← Complex.ofReal_mul] using
        Complex.hasSum_ofReal.mpr (wilson_exp_halfTr_div_c0_hasSum z x))
      (fun x => by simpa only [← Complex.ofReal_mul] using Complex.hasSum_ofReal.mpr (ih w hw x))
      (summable_productMajorant hβ z []) (summable_productMajorant hβ w ws)
      (fun n x => by simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using
        productCoeff_mul_char_le hβ [z] hz n x)
      (fun n x => by simpa only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] using
        productCoeff_mul_char_le hβ (w :: ws) hw n x) u
    have ht : Summable (fun n => productCoeff (z :: w :: ws) n * su2CharOnSU2 n u) :=
      (summable_productMajorant hβ z (w :: ws)).of_norm_bounded (fun n => by
        simpa only [Real.norm_eq_abs] using productCoeff_mul_char_le hβ _ hzs n u)
    convert ht.hasSum using 1
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, productDensity, ← integral_complex_ofReal]
    simp only [haarConv, ← Complex.ofReal_mul] at hconv
    rw [hconv]
    refine tsum_congr fun n => ?_
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (n + 1 : ℕ) ≠ 0 by omega)
    push_cast [productCoeff]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    field_simp
    push_cast
    ring

theorem measurable_tiltDensity (z : ℝ) : Measurable (tiltDensity z) :=
  (Real.continuous_exp.measurable.comp (measurable_const.mul SU2.measurable_halfTr)).div_const _

theorem tiltDensity_nonneg (z : ℝ) (u : SU2) : 0 ≤ tiltDensity z u :=
  div_nonneg (Real.exp_pos _).le (wilsonCharCoeff_zero_pos z).le

theorem measurable_productDensity : ∀ (z : ℝ) (zs : List ℝ), Measurable (productDensity z zs)
  | z, [] => measurable_tiltDensity z
  | z, w :: ws => by
    have hm : Measurable (fun p : SU2 × SU2 =>
        tiltDensity z p.1 * productDensity w ws (p.1⁻¹ * p.2)) :=
      ((measurable_tiltDensity z).comp measurable_fst).mul
        ((measurable_productDensity w ws).comp (measurable_fst.inv.mul measurable_snd))
    exact (hm.stronglyMeasurable.integral_prod_left' (μ := su2Haar)).measurable

theorem productDensity_nonneg : ∀ (z : ℝ) (zs : List ℝ) (u : SU2), 0 ≤ productDensity z zs u
  | z, [], u => tiltDensity_nonneg z u
  | z, w :: ws, _ =>
    integral_nonneg fun x => mul_nonneg (tiltDensity_nonneg z x) (productDensity_nonneg w ws _)

private theorem norm_productDensity_le {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (zs : List ℝ)
    (hzs : ∀ w ∈ z :: zs, 0 ≤ w ∧ w ≤ 6 * β) (u : SU2) :
    ‖productDensity z zs u‖ ≤ ∑' n : ℕ, (n + 1 : ℝ) ^ 2 * (readoutRate β ^ (z :: zs).length) ^ n := by
  let a (n : ℕ) := productCoeff (z :: zs) n * su2CharOnSU2 n u
  have hb (n : ℕ) : ‖a n‖ ≤ (n + 1 : ℝ) ^ 2 * (readoutRate β ^ (z :: zs).length) ^ n :=
    by simpa only [Real.norm_eq_abs] using productCoeff_mul_char_le hβ _ hzs n u
  have hs := summable_productMajorant hβ z zs
  rw [← (productDensity_hasSum hβ z zs hzs u).tsum_eq]
  exact (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb)).trans
    (Summable.tsum_le_tsum hb (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb) hs)

/-- The pushforward of independent central tilts by ordered multiplication
has this Haar density. The convolution is that of actual probability measures. -/
theorem productLaw_eq_withDensity {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (zs : List ℝ)
    (hzs : ∀ w ∈ z :: zs, 0 ≤ w ∧ w ≤ 6 * β) :
    productLaw z zs = su2Haar.withDensity (fun u => ENNReal.ofReal (productDensity z zs u)) := by
  induction zs generalizing z with
  | nil => rfl
  | cons w ws ih =>
    have hw (t : ℝ) (ht : t ∈ w :: ws) := hzs t (List.mem_cons_of_mem _ ht)
    have hz (t : ℝ) (ht : t ∈ [z]) := hzs t (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ht)))
    rw [productLaw, ih w hw, tiltLaw,
      mconv_withDensity_eq_mlconvolution (measurable_tiltDensity z).ennreal_ofReal
        (measurable_productDensity w ws).ennreal_ofReal]
    congr 1
    funext u
    rw [mlconvolution_def, productDensity]
    have hi : Integrable (fun x => tiltDensity z x * productDensity w ws (x⁻¹ * u)) su2Haar :=
      Integrable.of_bound ((measurable_tiltDensity z).mul
        ((measurable_productDensity w ws).comp (measurable_inv.mul_const u))).aestronglyMeasurable _
        (.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul (norm_productDensity_le hβ z [] hz x)
            (norm_productDensity_le hβ w ws hw (x⁻¹ * u)) (norm_nonneg _)
            ((norm_nonneg _).trans (norm_productDensity_le hβ z [] hz x)))
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x =>
      mul_nonneg (tiltDensity_nonneg z x) (productDensity_nonneg w ws _))]
    exact lintegral_congr fun x => (ENNReal.ofReal_mul (tiltDensity_nonneg z x)).symm

def readoutError (r : ℝ) : ℝ := ∑' n : ℕ, (n + 2 : ℝ) ^ 2 * r ^ (n + 1)

set_option maxHeartbeats 1200000 in
/-- Uniform pointwise Haar-density error for the product of at least one
bounded-tilt Wilson link. Each nontrivial mode acquires one factor per link. -/
theorem abs_productDensity_sub_one_le {β : ℝ} (hβ : 0 ≤ β) (z : ℝ) (zs : List ℝ)
    (hzs : ∀ w ∈ z :: zs, 0 ≤ w ∧ w ≤ 6 * β) (u : SU2) :
    |productDensity z zs u - 1| ≤ readoutError (readoutRate β ^ (zs.length + 1)) := by
  let a (n : ℕ) := productCoeff (z :: zs) n * su2CharOnSU2 n u
  have hs : Summable a := (productDensity_hasSum hβ z zs hzs u).summable
  have hprod (ts : List ℝ) : (ts.map fun w => wilsonCharRatio w 0).prod = 1 := by
    induction ts with
    | nil => rfl
    | cons w ws ih => rw [List.map_cons, List.prod_cons, ih, wilsonCharRatio_zero, one_mul]
  have hzero : a 0 = 1 := by
    simp only [a, productCoeff, Nat.cast_zero, zero_add, hprod, mul_one, su2CharOnSU2_zero]
  have he : productDensity z zs u - 1 = ∑' n : ℕ, a (n + 1) := by
    have hsum : (∑' n, a n) = productDensity z zs u := (productDensity_hasSum hβ z zs hzs u).tsum_eq
    rw [← hsum, hs.tsum_eq_zero_add, hzero, add_sub_cancel_left]
  rw [he, readoutError, ← Real.norm_eq_abs]
  have hinj : Function.Injective (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_right_cancel h
  have hm := (summable_productMajorant hβ z zs).comp_injective hinj
  have hb (n : ℕ) : ‖a (n + 1)‖ ≤ (n + 2 : ℝ) ^ 2 *
      (readoutRate β ^ (zs.length + 1)) ^ (n + 1) := by
    simpa [a, Real.norm_eq_abs, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
      productCoeff_mul_char_le hβ _ hzs (n + 1) u
  have hm' : Summable (fun n : ℕ => (n + 2 : ℝ) ^ 2 *
      (readoutRate β ^ (zs.length + 1)) ^ (n + 1)) := by
    simpa [Function.comp_def, Nat.cast_succ, add_assoc, one_add_one_eq_two] using hm
  have hn := hm'.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  exact (norm_tsum_le_tsum_norm hn).trans (Summable.tsum_le_tsum hb hn hm')

/-- Closed form of the full all-spin density error. -/
theorem readoutError_eq {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    readoutError r = (1 + r) / (1 - r) ^ 3 - 1 := by
  have hc : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  have hs := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hc).mul_left (2 : ℝ)).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 hc)
  have ht : HasSum (fun n : ℕ => (n + 1 : ℝ) ^ 2 * r ^ n)
      (2 * (1 / (1 - r) ^ 3) - 1 / (1 - r) ^ 2) := by
    refine hs.congr_fun fun n => ?_
    rw [Nat.cast_choose_two, Nat.choose_one_right]
    push_cast
    ring
  have hT := ht.tsum_eq
  rw [ht.summable.tsum_eq_zero_add] at hT
  simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one,
    Nat.cast_succ, add_assoc, one_add_one_eq_two] at hT
  rw [readoutError, eq_sub_iff_add_eq]
  have hp : (1 - r) ≠ 0 := (sub_pos.mpr hr).ne'
  rw [add_comm, hT]
  field_simp
  ring

/-- Increasing the contraction factor increases the full error bound. -/
theorem readoutError_mono {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    readoutError r ≤ readoutError s := by
  have hi : Function.Injective (fun n : ℕ => n + 1) := fun _ _ h => Nat.add_right_cancel h
  have hS (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t < 1) :
      Summable (fun n : ℕ => (n + 2 : ℝ) ^ 2 * t ^ (n + 1)) := by
    simpa [Function.comp_def, Nat.cast_succ, add_assoc, one_add_one_eq_two]
      using (summable_spinMajorant h₀ h₁).comp_injective hi
  exact Summable.tsum_le_tsum (fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrs _) (sq_nonneg _))
    (hS r hr0 (hrs.trans_lt hs)) (hS s (hr0.trans hrs) hs)

/-- Linear bound on the all-spin error once the product rate is small. -/
theorem readoutError_le_mul {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1 / 2) :
    readoutError r ≤ 32 * r := by
  have hpos : 0 < 1 - r := by linarith
  have hd : (1 / 8 : ℝ) ≤ (1 - r) ^ 3 := by
    calc
      (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
      _ ≤ (1 - r) ^ 3 := by gcongr; linarith
  have hn : (4 - 3 * r + r ^ 2) * r ≤ 4 * r := by
    have hp := mul_nonneg hr₀ (show 0 ≤ 3 - r by linarith)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hr₀
  rw [readoutError_eq hr₀ (by linarith), sub_le_iff_le_add, div_le_iff₀ (pow_pos hpos _)]
  calc
    1 + r = (1 - r) ^ 3 + (4 - 3 * r + r ^ 2) * r := by ring
    _ ≤ (1 - r) ^ 3 + 4 * r := add_le_add_right hn _
    _ ≤ (1 - r) ^ 3 + 32 * r * (1 - r) ^ 3 := by
      apply add_le_add_right
      calc
        4 * r = 32 * r * (1 / 8) := by ring
        _ ≤ 32 * r * (1 - r) ^ 3 := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (32 * r + 1) * (1 - r) ^ 3 := by ring

/-- Exponential in the selected link count, with the exact coupling scale
of the Wilson rate used by the character bound. -/
theorem readoutRate_pow_le_exp {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    readoutRate β ^ k ≤ Real.exp (-(k : ℝ) / (1 + 4 * β)) := by
  have h : readoutRate β ≤ Real.exp (-1 / (1 + 4 * β)) := by
    calc
      readoutRate β = -1 / (1 + 4 * β) + 1 := by
        rw [readoutRate]
        field_simp
        ring
      _ ≤ _ := Real.add_one_le_exp _
  calc
    readoutRate β ^ k ≤ Real.exp (-1 / (1 + 4 * β)) ^ k :=
      pow_le_pow_left₀ (readoutRate_nonneg hβ) h _
    _ = Real.exp (-(k : ℝ) / (1 + 4 * β)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

#print axioms productDensity_hasSum
#print axioms productLaw_eq_withDensity
#print axioms abs_productDensity_sub_one_le
#print axioms readoutError_eq
#print axioms readoutError_le_mul
#print axioms readoutRate_pow_le_exp

end MathIR.YM.SU2WilsonTiltProduct
