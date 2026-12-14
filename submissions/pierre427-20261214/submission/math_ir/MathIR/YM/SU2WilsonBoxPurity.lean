import MathIR.YM.SU2WilsonRectangularAllLinks
import MathIR.YM.SU2PeriodicPartitionPurityBridge

/-! Period doubling on the same normalized rectangular Wilson partition,
with each coordinate in turn used as the transfer direction.

**Attribution.** The cube-deficit criterion here (`cubeDeficit`, `cubeDeficit_doubling_sharp`,
`physicalGap_of_cubeDeficit_sharp`) is the 4D SU(2) transcription of the 2D finite-volume
criterion of OpenAI, *Sharp mass bounds for the two-dimensional O(4) model* (openai/math preprint, 2026-09-23), eq. (2.8), Lemma 2.1 and Prop. 2.2, reused in OpenAI, *The canonical massive continuum limit of the two-dimensional O(3) model* (2026-10-04), Lemma 8.2 and Prop. 8.3. What this module adds is the 4D form (contrast
`16 = 2⁴`, four axis doublings, constants `1/200` and `100`) and the kernel-checked proof. -/

set_option autoImplicit false

noncomputable section

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2PeriodicPartitionPurity
open MathIR.YM.ThermalPartitionPurity
open MathIR.YM.SU2PeriodicCylinderClusterLift (spatialTorus3D_p0_injective)
open MathIR.YM.SU2WilsonRectangularAllLinks
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.BridgeTwoMarkedThermalToVacuum (Zth excZ excZ_nonneg Zth_eq_one_add_exc)

namespace MathIR.YM.SU2WilsonBoxPurity

abbrev Lengths := Fin 4 → ℕ

/-- Fully rectangular partition, indexed by the ordered coordinate lengths. -/
def partition (n : Lengths) (β : ℝ) : ℝ :=
  if h : ∀ i, 2 ≤ n i then boxWilsonZ (n 0) (n 1) (n 2) (n 3)
    (h 0) (h 1) (h 2) (h 3) β else 0

def doubleAxis (n : Lengths) (i : Fin 4) : Lengths :=
  Function.update n i (2*n i)

private def rotate (n : Lengths) : Lengths := fun i => n (i+1)

theorem doubleAxis_valid {n : Lengths} (h : ∀ i, 2 ≤ n i) (i : Fin 4) :
    ∀ j, 2 ≤ doubleAxis n i j := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [doubleAxis, Function.update_self]
    have hi := h i
    omega
  · simpa only [doubleAxis, Function.update_of_ne he] using h j

private theorem partition_rotate {n : Lengths} (h : ∀ i, 2 ≤ n i) (β : ℝ) :
    partition (rotate n) β = partition n β := by
  have hr (i : Fin 4) : 2 ≤ rotate n i := h (i+1)
  rw [partition, dif_pos hr, partition, dif_pos h]
  exact (boxWilsonZ_cycle (h 0) (h 1) (h 2) (h 3) β).symm

theorem partition_pos {n : Lengths} (h : ∀ i, 2 ≤ n i) (β : ℝ) :
    0 < partition n β := by
  rw [partition, dif_pos h]
  letI : NeZero (n 0) := ⟨by have := h 0; omega⟩
  letI : NeZero (n 1) := ⟨by have := h 1; omega⟩
  letI : NeZero (n 2) := ⟨by have := h 2; omega⟩
  letI : NeZero (n 3) := ⟨by have := h 3; omega⟩
  unfold boxWilsonZ
  rw [box_partition_eq (h 0) (h 1) (h 2) (h 3)]
  exact full4DPeriodicWilsonPartition_pos _ β _

def axisPurity (n : Lengths) (β : ℝ) (i : Fin 4) : ℝ :=
  partition (doubleAxis n i) β / (partition n β)^2

private theorem rotate_doubleAxis (n : Lengths) (i : Fin 4) :
    rotate (doubleAxis n (i+1)) = doubleAxis (rotate n) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [rotate, doubleAxis, Function.update_self]
  · have h' : j+1 ≠ i+1 := fun hEq => h (add_right_cancel hEq)
    simp only [rotate, doubleAxis, Function.update_of_ne h, Function.update_of_ne h']

private theorem axisPurity_rotate {n : Lengths} (h : ∀ i, 2 ≤ n i) (β : ℝ) (i : Fin 4) :
    axisPurity (rotate n) β i = axisPurity n β (i+1) := by
  unfold axisPurity
  rw [← rotate_doubleAxis, partition_rotate (doubleAxis_valid h _), partition_rotate h]

/-- Doubling the thermal period squares each nonvacuum Boltzmann weight.
A purity deficit at most u ≤ 1/2 falls to at most 8u². -/
private theorem partitionPurity_doubling {ι : Type*} [DecidableEq ι] {E : ι → ℝ}
    (i₀ : ι) (hzero : E i₀ = 0) (hE : ∀ i, 0 ≤ E i) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable (fun i => Real.exp (-(t*E i))))
    (hs2 : Summable (fun i => Real.exp (-((2*t)*E i))))
    (hs4 : Summable (fun i => Real.exp (-((2*(2*t))*E i)))) :
    Zth E (2*t) / (Zth E t)^2 ≤ 1 ∧
    ∀ u : ℝ, u ≤ 1/2 → 1-u ≤ Zth E (2*t) / (Zth E t)^2 →
      1-8*u^2 ≤ Zth E (2*(2*t)) / (Zth E (2*t))^2 := by
  let x := excZ E t i₀
  let y := excZ E (2*t) i₀
  have hx : 0 ≤ x := excZ_nonneg t i₀
  have hy : 0 ≤ y := excZ_nonneg (2*t) i₀
  have hZ : Zth E t = 1+x := Zth_eq_one_add_exc i₀ hzero hs
  have hZ2 : Zth E (2*t) = 1+y := Zth_eq_one_add_exc i₀ hzero hs2
  have hZ4 : 1 ≤ Zth E (2*(2*t)) := by
    rw [Zth_eq_one_add_exc i₀ hzero hs4]
    linarith [excZ_nonneg (2*(2*t)) i₀ (E := E)]
  have hZpos : 0 < Zth E t := by rw [hZ]; positivity
  have hZ2pos : 0 < Zth E (2*t) := by rw [hZ2]; positivity
  have hmono : Zth E (2*t) ≤ Zth E t :=
    hs2.tsum_le_tsum (fun i => Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg ht (hE i)])) hs
  have hupper : Zth E (2*t) / (Zth E t)^2 ≤ 1 / Zth E t := by
    calc
      _ ≤ (Zth E t) / (Zth E t)^2 := div_le_div_of_nonneg_right hmono (sq_nonneg _)
      _ = _ := by field_simp
  refine ⟨hupper.trans (by
    rw [div_le_iff₀ hZpos, one_mul, hZ]
    linarith), ?_⟩
  intro u hu hp
  have hux : (1-u)*(1+x) ≤ 1 := by
    have h := (le_div_iff₀ hZpos).mp (hp.trans hupper)
    rwa [hZ] at h
  have hx_le : x ≤ 2*u := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-u by linarith) hx]
  let w (s : ℝ) (i : ι) := if i = i₀ then 0 else Real.exp (-(s*E i))
  have hw (s : ℝ) (i : ι) : 0 ≤ w s i := by unfold w; split <;> positivity
  have hws : Summable (w t) := hs.of_nonneg_of_le (hw t) (fun i => by unfold w; split_ifs <;> first | exact le_rfl | exact Real.exp_nonneg _)
  have hws2 : Summable (w (2*t)) :=
    hs2.of_nonneg_of_le (hw (2*t)) (fun i => by unfold w; split_ifs <;> first | exact le_rfl | exact Real.exp_nonneg _)
  have hW (i : ι) : w (2*t) i = (w t i)^2 := by
    unfold w
    split
    · norm_num
    · rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
  have hyl : y ≤ x^2 := by
    change (∑' i, w (2*t) i) ≤ x^2
    calc
      _ ≤ ∑' i, x * w t i := hws2.tsum_le_tsum (fun i => by
        rw [hW, sq]
        exact mul_le_mul_of_nonneg_right (hws.le_tsum i (fun j _ => hw t j)) (hw t i))
        (hws.mul_left x)
      _ = _ := by rw [tsum_mul_left]; change x*x = x^2; ring
  have hu0 : 0 ≤ 2*u := hx.trans hx_le
  have hy_le : y ≤ 4*u^2 := hyl.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hx_le) (add_nonneg hx hu0)])
  have hsmall : 1 - 2*y ≤ 1/(1+y)^2 := by
    apply (le_div_iff₀ (pow_pos (by positivity) _)).mpr
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) hy]
  calc
    _ ≤ 1-2*y := by linarith
    _ ≤ _ := hsmall
    _ ≤ _ := by rw [hZ2]; exact div_le_div_of_nonneg_right hZ4 (sq_nonneg _)


private theorem axisZeroPurity_step {n : Lengths} (h : ∀ i, 2 ≤ n i) {β : ℝ} (hβ : 0 ≤ β) :
    axisPurity n β 0 ≤ 1 ∧
    ∀ u : ℝ, u ≤ 1/2 → 1-u ≤ axisPurity n β 0 →
      1-8*u^2 ≤ axisPurity (doubleAxis n 0) β 0 := by
  let R := n 0
  let X := n 1
  let Y := n 2
  let Z := n 3
  letI : NeZero R := ⟨by have := h 0; omega⟩
  letI : NeZero X := ⟨by have := h 1; omega⟩
  letI : NeZero Y := ⟨by have := h 2; omega⟩
  letI : NeZero Z := ⟨by have := h 3; omega⟩
  letI : NeZero (2*R) := ⟨by have := h 0; omega⟩
  letI : NeZero (2*(2*R)) := ⟨by have := h 0; omega⟩
  let S := spatialTorusRect3D X Y Z
  let E := MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair S β
  let ev := physExcitationEnergy S hβ E
  let thermal := MathIR.YM.BridgeTwoMarkedThermalToVacuum.Zth ev
  have hR : 2 ≤ R := h 0
  have hR2 : 2 ≤ 2*R := by omega
  have hR4 : 2 ≤ 2*(2*R) := by omega
  have hX : 2 ≤ X := h 1
  have hY : 2 ≤ Y := h 2
  have hZ : 2 ≤ Z := h 3
  have h0 : partition n β = thermal R * E.r0^R := by
    rw [partition, dif_pos h]
    exact boxWilsonZ_eq_physicalTrace hR hX hY hZ hβ E
  have h2 : partition (doubleAxis n 0) β = thermal (2*R) * E.r0^(2*R) := by
    rw [partition, dif_pos (doubleAxis_valid h 0)]
    simp only [doubleAxis, Function.update_self,
      Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using boxWilsonZ_eq_physicalTrace hR2 hX hY hZ hβ E
  have h4 : partition (doubleAxis (doubleAxis n 0) 0) β =
      thermal (2*(2*R)) * E.r0^(2*(2*R)) := by
    rw [partition, dif_pos (doubleAxis_valid (doubleAxis_valid h 0) 0)]
    simp only [doubleAxis, Function.update_self,
      Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using boxWilsonZ_eq_physicalTrace hR4 hX hY hZ hβ E
  have hpos (r : ℕ) [NeZero r] (hr : 2 ≤ r) : 0 < thermal r :=
    zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E r hr).2.2
  have hp0 : axisPurity n β 0 = thermal (2*R) / (thermal R)^2 := by
    rw [axisPurity, h0, h2, mul_pow, show E.r0^(2*R) = (E.r0^R)^2 by rw [← pow_mul, Nat.mul_comm]]
    field_simp [(hpos R hR).ne', E.r0_pos.ne']
  have hp2 : axisPurity (doubleAxis n 0) β 0 = thermal (2*(2*R)) / (thermal (2*R))^2 := by
    rw [axisPurity, h2, h4, mul_pow, show E.r0^(2*(2*R)) = (E.r0^(2*R))^2 by rw [← pow_mul, Nat.mul_comm]]
    field_simp [(hpos _ hR2).ne', E.r0_pos.ne']
  rw [hp0, hp2]
  exact partitionPurity_doubling (physZeroIdx S hβ E)
    (physExcitationEnergy_zero S hβ E) (physExcitationEnergy_nonneg S hβ E) (Nat.cast_nonneg R)
    (physZth_eq_normalized_seamGauge S hβ E R hR).1
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (physZth_eq_normalized_seamGauge S hβ E (2*R) hR2).1)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (physZth_eq_normalized_seamGauge S hβ E (2*(2*R)) hR4).1)

/-- Sharp form of the period-doubling purity bound.  The excited weight `x` obeys both
`y ≤ x` and `y ≤ x^2`, so a purity deficit `u ≤ 1/16` forces `x ≤ u / (2(1-u)^2)` and the
doubled-period purity is at least `1/(1+u^2/3)^2`. -/
private theorem partitionPurity_doubling_sharp {ι : Type*} [DecidableEq ι] {E : ι → ℝ}
    (i₀ : ι) (hzero : E i₀ = 0) (hE : ∀ i, 0 ≤ E i) {t : ℝ} (ht : 0 ≤ t)
    (hs : Summable (fun i => Real.exp (-(t*E i))))
    (hs2 : Summable (fun i => Real.exp (-((2*t)*E i))))
    (hs4 : Summable (fun i => Real.exp (-((2*(2*t))*E i)))) :
    ∀ u : ℝ, 0 ≤ u → u ≤ 1/16 → 1-u ≤ Zth E (2*t) / (Zth E t)^2 →
      1/(1+u^2/3)^2 ≤ Zth E (2*(2*t)) / (Zth E (2*t))^2 := by
  intro u hu0 hu hp
  let x := excZ E t i₀
  let y := excZ E (2*t) i₀
  have hx : 0 ≤ x := excZ_nonneg t i₀
  have hy : 0 ≤ y := excZ_nonneg (2*t) i₀
  have hZ : Zth E t = 1+x := Zth_eq_one_add_exc i₀ hzero hs
  have hZ2 : Zth E (2*t) = 1+y := Zth_eq_one_add_exc i₀ hzero hs2
  have hZ4 : 1 ≤ Zth E (2*(2*t)) := by
    rw [Zth_eq_one_add_exc i₀ hzero hs4]
    linarith [excZ_nonneg (2*(2*t)) i₀ (E := E)]
  have hmono : Zth E (2*t) ≤ Zth E t :=
    hs2.tsum_le_tsum (fun i => Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg ht (hE i)])) hs
  have hyx : y ≤ x := by rw [hZ, hZ2] at hmono; linarith
  let w (s : ℝ) (i : ι) := if i = i₀ then 0 else Real.exp (-(s*E i))
  have hw (s : ℝ) (i : ι) : 0 ≤ w s i := by unfold w; split <;> positivity
  have hws : Summable (w t) := hs.of_nonneg_of_le (hw t) (fun i => by unfold w; split_ifs <;> first | exact le_rfl | exact Real.exp_nonneg _)
  have hws2 : Summable (w (2*t)) :=
    hs2.of_nonneg_of_le (hw (2*t)) (fun i => by unfold w; split_ifs <;> first | exact le_rfl | exact Real.exp_nonneg _)
  have hW (i : ι) : w (2*t) i = (w t i)^2 := by
    unfold w
    split
    · norm_num
    · rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
  have hyl : y ≤ x^2 := by
    change (∑' i, w (2*t) i) ≤ x^2
    calc
      _ ≤ ∑' i, x * w t i := hws2.tsum_le_tsum (fun i => by
        rw [hW, sq]
        exact mul_le_mul_of_nonneg_right (hws.le_tsum i (fun j _ => hw t j)) (hw t i))
        (hws.mul_left x)
      _ = _ := by rw [tsum_mul_left]; change x*x = x^2; ring
  have hZpos : 0 < Zth E t := by rw [hZ]; positivity
  have hpx : (1-u)*(1+x)^2 ≤ 1+y := by
    have h := (le_div_iff₀ (pow_pos hZpos 2)).mp hp
    rwa [hZ, hZ2] at h
  -- first: (1-u)(1+x) ≤ 1, from y ≤ x
  have hlin : (1-u)*(1+x) ≤ 1 := by
    have h1 : (1-u)*(1+x)^2 ≤ 1+x := hpx.trans (by linarith)
    have h2 : 0 < 1+x := by linarith
    nlinarith [h1, h2]
  -- second: 2x ≤ u (1+x)^2, from y ≤ x^2
  have hquad : 2*x ≤ u*(1+x)^2 := by nlinarith [hpx, hyl]
  have hu1 : 0 < 1-u := by linarith
  -- combine: 2 x (1-u)^2 ≤ u ((1-u)(1+x))^2 ≤ u
  have hsq : ((1-u)*(1+x))^2 ≤ 1 := by
    have h0 : 0 ≤ (1-u)*(1+x) := by positivity
    nlinarith [hlin, h0]
  have hx2 : 2*x*(1-u)^2 ≤ u := by
    have := mul_le_mul_of_nonneg_left hquad (sq_nonneg (1-u))
    nlinarith [this, mul_le_mul_of_nonneg_left hsq hu0]
  -- (1-u)^4 ≥ 3/4 for u ≤ 1/16
  have hq4 : 3/4 ≤ (1-u)^2*(1-u)^2 := by
    have hb : 15/16 ≤ 1-u := by linarith
    have hb2 : (15/16:ℝ)^2 ≤ (1-u)^2 := pow_le_pow_left₀ (by norm_num) hb 2
    nlinarith [hb2]
  have hxx : 3*x^2 ≤ u^2 := by
    -- 4 x^2 (1-u)^4 ≤ u^2 and (1-u)^4 ≥ 3/4
    have h4 : (2*x*(1-u)^2)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) hx2 2
    nlinarith [h4, hq4, sq_nonneg x]
  have hyw : y ≤ u^2/3 := by linarith [hyl, hxx]
  have hZ2pos : 0 < Zth E (2*t) := by rw [hZ2]; positivity
  calc
    (1:ℝ)/(1+u^2/3)^2 ≤ 1/(1+y)^2 := by
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ ≤ Zth E (2*(2*t)) / (Zth E (2*t))^2 := by
      rw [hZ2]; exact div_le_div_of_nonneg_right hZ4 (sq_nonneg _)

private theorem axisZeroPurity_step_sharp {n : Lengths} (h : ∀ i, 2 ≤ n i) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ u : ℝ, 0 ≤ u → u ≤ 1/16 → 1-u ≤ axisPurity n β 0 →
      1/(1+u^2/3)^2 ≤ axisPurity (doubleAxis n 0) β 0 := by
  let R := n 0
  let X := n 1
  let Y := n 2
  let Z := n 3
  letI : NeZero R := ⟨by have := h 0; omega⟩
  letI : NeZero X := ⟨by have := h 1; omega⟩
  letI : NeZero Y := ⟨by have := h 2; omega⟩
  letI : NeZero Z := ⟨by have := h 3; omega⟩
  letI : NeZero (2*R) := ⟨by have := h 0; omega⟩
  letI : NeZero (2*(2*R)) := ⟨by have := h 0; omega⟩
  let S := spatialTorusRect3D X Y Z
  let E := MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair S β
  let ev := physExcitationEnergy S hβ E
  let thermal := MathIR.YM.BridgeTwoMarkedThermalToVacuum.Zth ev
  have hR : 2 ≤ R := h 0
  have hR2 : 2 ≤ 2*R := by omega
  have hR4 : 2 ≤ 2*(2*R) := by omega
  have hX : 2 ≤ X := h 1
  have hY : 2 ≤ Y := h 2
  have hZ : 2 ≤ Z := h 3
  have h0 : partition n β = thermal R * E.r0^R := by
    rw [partition, dif_pos h]
    exact boxWilsonZ_eq_physicalTrace hR hX hY hZ hβ E
  have h2 : partition (doubleAxis n 0) β = thermal (2*R) * E.r0^(2*R) := by
    rw [partition, dif_pos (doubleAxis_valid h 0)]
    simp only [doubleAxis, Function.update_self,
      Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using boxWilsonZ_eq_physicalTrace hR2 hX hY hZ hβ E
  have h4 : partition (doubleAxis (doubleAxis n 0) 0) β =
      thermal (2*(2*R)) * E.r0^(2*(2*R)) := by
    rw [partition, dif_pos (doubleAxis_valid (doubleAxis_valid h 0) 0)]
    simp only [doubleAxis, Function.update_self,
      Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using boxWilsonZ_eq_physicalTrace hR4 hX hY hZ hβ E
  have hpos (r : ℕ) [NeZero r] (hr : 2 ≤ r) : 0 < thermal r :=
    zero_lt_one.trans_le (physZth_eq_normalized_seamGauge S hβ E r hr).2.2
  have hp0 : axisPurity n β 0 = thermal (2*R) / (thermal R)^2 := by
    rw [axisPurity, h0, h2, mul_pow, show E.r0^(2*R) = (E.r0^R)^2 by rw [← pow_mul, Nat.mul_comm]]
    field_simp [(hpos R hR).ne', E.r0_pos.ne']
  have hp2 : axisPurity (doubleAxis n 0) β 0 = thermal (2*(2*R)) / (thermal (2*R))^2 := by
    rw [axisPurity, h2, h4, mul_pow, show E.r0^(2*(2*R)) = (E.r0^(2*R))^2 by rw [← pow_mul, Nat.mul_comm]]
    field_simp [(hpos _ hR2).ne', E.r0_pos.ne']
  rw [hp0, hp2]
  exact partitionPurity_doubling_sharp (physZeroIdx S hβ E)
    (physExcitationEnergy_zero S hβ E) (physExcitationEnergy_nonneg S hβ E) (Nat.cast_nonneg R)
    (physZth_eq_normalized_seamGauge S hβ E R hR).1
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (physZth_eq_normalized_seamGauge S hβ E (2*R) hR2).1)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (physZth_eq_normalized_seamGauge S hβ E (2*(2*R)) hR4).1)

/-- The four-axis doubling estimate is on one normalized Wilson law.
The transfer direction changes by exact rotation of links and plaquettes. -/
theorem axisPurity_step {n : Lengths} (h : ∀ i, 2 ≤ n i) {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin 4) :
    axisPurity n β i ≤ 1 ∧
    ∀ u : ℝ, u ≤ 1/2 → 1-u ≤ axisPurity n β i →
      1-8*u^2 ≤ axisPurity (doubleAxis n i) β i := by
  let P (n : Lengths) (i : Fin 4) :=
    axisPurity n β i ≤ 1 ∧
      ∀ u : ℝ, u ≤ 1/2 → 1-u ≤ axisPurity n β i →
        1-8*u^2 ≤ axisPurity (doubleAxis n i) β i
  have hstep (a : Lengths) (ha : ∀ j, 2 ≤ a j) (j : Fin 4) :
      P (rotate a) j → P a (j+1) := by
    intro hj
    simpa only [P, ← rotate_doubleAxis, axisPurity_rotate ha,
      axisPurity_rotate (doubleAxis_valid ha (j+1))] using hj
  have hr {a : Lengths} (ha : ∀ j, 2 ≤ a j) : ∀ j, 2 ≤ rotate a j :=
    fun j => ha (j+1)
  fin_cases i
  · exact axisZeroPurity_step h hβ
  · exact hstep n h 0 (axisZeroPurity_step (hr h) hβ)
  · exact hstep n h 1 (hstep _ (hr h) 0 (axisZeroPurity_step (hr (hr h)) hβ))
  · exact hstep n h 2 (hstep _ (hr h) 1 (hstep _ (hr (hr h)) 0
      (axisZeroPurity_step (hr (hr (hr h))) hβ)))

/-- Sharp period doubling in every coordinate direction, on the same normalized Wilson law. -/
theorem axisPurity_step_sharp {n : Lengths} (h : ∀ i, 2 ≤ n i) {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin 4) :
    ∀ u : ℝ, 0 ≤ u → u ≤ 1/16 → 1-u ≤ axisPurity n β i →
      1/(1+u^2/3)^2 ≤ axisPurity (doubleAxis n i) β i := by
  let P (n : Lengths) (i : Fin 4) :=
    ∀ u : ℝ, 0 ≤ u → u ≤ 1/16 → 1-u ≤ axisPurity n β i →
      1/(1+u^2/3)^2 ≤ axisPurity (doubleAxis n i) β i
  have hstep (a : Lengths) (ha : ∀ j, 2 ≤ a j) (j : Fin 4) :
      P (rotate a) j → P a (j+1) := by
    intro hj
    simpa only [P, ← rotate_doubleAxis, axisPurity_rotate ha,
      axisPurity_rotate (doubleAxis_valid ha (j+1))] using hj
  have hr {a : Lengths} (ha : ∀ j, 2 ≤ a j) : ∀ j, 2 ≤ rotate a j :=
    fun j => ha (j+1)
  fin_cases i
  · exact axisZeroPurity_step_sharp h hβ
  · exact hstep n h 0 (axisZeroPurity_step_sharp (hr h) hβ)
  · exact hstep n h 1 (hstep _ (hr h) 0 (axisZeroPurity_step_sharp (hr (hr h)) hβ))
  · exact hstep n h 2 (hstep _ (hr h) 1 (hstep _ (hr (hr h)) 0
      (axisZeroPurity_step_sharp (hr (hr (hr h))) hβ)))


private def logZ (n : Lengths) (β : ℝ) : ℝ := Real.log (partition n β)

private def axisDeficit (n : Lengths) (β : ℝ) (i : Fin 4) : ℝ :=
  2*logZ n β - logZ (doubleAxis n i) β

private theorem axisDeficit_eq_neg_log {n : Lengths} (hn : ∀ j, 2 ≤ n j)
    (β : ℝ) (i : Fin 4) :
    axisDeficit n β i = -Real.log (axisPurity n β i) := by
  unfold axisDeficit axisPurity logZ
  rw [Real.log_div (partition_pos (doubleAxis_valid hn i) β).ne'
    (pow_ne_zero _ (partition_pos hn β).ne'), Real.log_pow]
  push_cast
  ring

private theorem axisDeficit_nonneg {n : Lengths} (hn : ∀ j, 2 ≤ n j)
    {β : ℝ} (hβ : 0 ≤ β) (i : Fin 4) : 0 ≤ axisDeficit n β i := by
  rw [axisDeficit_eq_neg_log hn]
  apply neg_nonneg.mpr
  exact Real.log_nonpos
    ((div_pos (partition_pos (doubleAxis_valid hn i) β) (pow_pos (partition_pos hn β) _)).le)
    (axisPurity_step hn hβ i).1

private theorem neg_log_one_sub_le {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    -Real.log (1-x) ≤ 2*x := by
  have hpos : 0 < 1-x := by linarith
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans ?_
  rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ hpos]
  nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]

private theorem axisDeficit_doubling {n : Lengths} (hn : ∀ j, 2 ≤ n j)
    {β : ℝ} (hβ : 0 ≤ β) (i : Fin 4) (hu : axisDeficit n β i ≤ 1/4) :
    axisDeficit (doubleAxis n i) β i ≤ 16*(axisDeficit n β i)^2 := by
  let u := axisDeficit n β i
  have hu0 : 0 ≤ u := axisDeficit_nonneg hn hβ i
  have hp : 1-u ≤ axisPurity n β i := by
    have he : Real.exp (-u) = axisPurity n β i := by
      unfold u
      rw [axisDeficit_eq_neg_log hn, neg_neg, Real.exp_log]
      unfold axisPurity
      exact div_pos (partition_pos (doubleAxis_valid hn i) β) (pow_pos (partition_pos hn β) _)
    rw [← he]
    linarith [Real.add_one_le_exp (-u)]
  have hp2 := (axisPurity_step hn hβ i).2 u (by linarith) hp
  have hs : 8*u^2 ≤ 1/2 := by
    have h := mul_nonneg (show 0 ≤ 1/4-u by linarith) (show 0 ≤ 1/4+u by positivity)
    nlinarith only [h]
  have hp' : 0 < 1-8*u^2 := by linarith
  rw [axisDeficit_eq_neg_log (doubleAxis_valid hn i)]
  calc
    _ ≤ -Real.log (1-8*u^2) := neg_le_neg (Real.log_le_log hp' hp2)
    _ ≤ 16*u^2 := (neg_log_one_sub_le (by positivity) hs).trans_eq (by ring)


/-- Sharp axis-deficit doubling: a deficit `u ≤ 1/16` falls to at most `(2/3) u^2`. -/
private theorem axisDeficit_doubling_sharp {n : Lengths} (hn : ∀ j, 2 ≤ n j)
    {β : ℝ} (hβ : 0 ≤ β) (i : Fin 4) (hu : axisDeficit n β i ≤ 1/16) :
    axisDeficit (doubleAxis n i) β i ≤ 2/3*(axisDeficit n β i)^2 := by
  let u := axisDeficit n β i
  have hu0 : 0 ≤ u := axisDeficit_nonneg hn hβ i
  have hp : 1-u ≤ axisPurity n β i := by
    have he : Real.exp (-u) = axisPurity n β i := by
      unfold u
      rw [axisDeficit_eq_neg_log hn, neg_neg, Real.exp_log]
      unfold axisPurity
      exact div_pos (partition_pos (doubleAxis_valid hn i) β) (pow_pos (partition_pos hn β) _)
    rw [← he]
    linarith [Real.add_one_le_exp (-u)]
  have hp2 := axisPurity_step_sharp hn hβ i u hu0 hu hp
  have hw : 0 < 1+u^2/3 := by positivity
  have hpos : 0 < 1/(1+u^2/3)^2 := by positivity
  rw [axisDeficit_eq_neg_log (doubleAxis_valid hn i)]
  have hlog : Real.log (1/(1+u^2/3)^2) ≤ Real.log (axisPurity (doubleAxis n i) β i) :=
    Real.log_le_log hpos hp2
  have he : Real.log (1/(1+u^2/3)^2) = -(2*Real.log (1+u^2/3)) := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  have hl : Real.log (1+u^2/3) ≤ u^2/3 := by
    have := Real.log_le_sub_one_of_pos hw
    linarith
  change -Real.log (axisPurity (doubleAxis n i) β i) ≤ 2/3*u^2
  linarith

private def scaleAxes (n : Lengths) (is : List (Fin 4)) : Lengths :=
  is.foldl doubleAxis n

private theorem scaleAxes_valid {n : Lengths} (hn : ∀ j, 2 ≤ n j) (is : List (Fin 4)) :
    ∀ j, 2 ≤ scaleAxes n is j := by
  induction is generalizing n with
  | nil => exact hn
  | cons i is ih => exact ih (doubleAxis_valid hn i)

private theorem logZ_scaleAxes_le {n : Lengths} (hn : ∀ j, 2 ≤ n j) {β : ℝ}
    (hβ : 0 ≤ β) (is : List (Fin 4)) :
    logZ (scaleAxes n is) β ≤ 2^is.length * logZ n β := by
  induction is generalizing n with
  | nil => simp [scaleAxes]
  | cons i is ih =>
    have hmono : logZ (doubleAxis n i) β ≤ 2*logZ n β :=
      sub_nonneg.mp (axisDeficit_nonneg hn hβ i)
    change logZ (scaleAxes (doubleAxis n i) is) β ≤ 2^(is.length+1)*logZ n β
    exact (ih (doubleAxis_valid hn i)).trans
      ((mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by rw [pow_succ]; ring))

def cube (L : ℕ) : Lengths := fun _ => L

/-- The logarithmic deficit of the ratio between two fully isotropic cubes
at the same bare coupling. All sixteen copies have the same normalization.
This is the 4D analogue of the box deficit `4 log Z(n,n) − log Z(2n,2n)` of the 2D O(4)
sigma-model criterion (OpenAI O(4) preprint, 2026-09-23, eq. (2.8)). -/
def cubeDeficit (L : ℕ) (β : ℝ) : ℝ :=
  16*logZ (cube L) β - logZ (cube (2*L)) β

private def nextBox (L k : ℕ) : Lengths := fun i => if i.val < k then 4*L else 2*L

private def previousBox (L : ℕ) (k : Fin 4) : Lengths :=
  Function.update (nextBox L k.val) k L

private def doublingList : List (Fin 4) := [0,1,2,3]

private def omittedAxis : Fin 4 → List (Fin 4) :=
  ![[1,2,3], [0,2,3], [0,1,3], [0,1,2]]

private theorem previousBox_eq_scaleAxes (L : ℕ) (k : Fin 4) :
    previousBox L k =
      scaleAxes (cube L) (omittedAxis k ++ doublingList.take k.val) := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [previousBox, nextBox, scaleAxes, cube, doublingList, omittedAxis, doubleAxis, Function.update, Fin.ext_iff] <;>
    omega

private theorem length_previous (k : Fin 4) :
    (omittedAxis k ++ doublingList.take k.val).length = 3+k.val := by
  fin_cases k <;> decide

private theorem doubleAxis_previousBox (L : ℕ) (k : Fin 4) :
    doubleAxis (previousBox L k) k = nextBox L k.val := by
  funext i
  by_cases he : i = k
  · subst i
    simp [doubleAxis, previousBox, nextBox]
  · simp [doubleAxis, previousBox, Function.update_of_ne he]

private theorem doubleAxis_nextBox (L : ℕ) (k : Fin 4) :
    doubleAxis (nextBox L k.val) k = nextBox L (k.val+1) := by
  funext i
  by_cases he : i = k
  · subst i
    simp [doubleAxis, nextBox]
    omega
  · have hn : i.val ≠ k.val := fun h => he (Fin.ext h)
    have htest : i.val < k.val+1 ↔ i.val < k.val := by omega
    simp [doubleAxis, nextBox, Function.update_of_ne he, htest]

theorem cubeDeficit_nonneg {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ cubeDeficit L β := by
  have h := logZ_scaleAxes_le (n := cube L) (fun _ => hL) hβ doublingList
  have he : scaleAxes (cube L) doublingList = cube (2*L) := by
    funext i
    fin_cases i <;> rfl
  rw [he] at h
  exact sub_nonneg.mpr (by norm_num [doublingList] at h; exact h)

/-- A small free-energy difference at one box size contracts quadratically
under doubling all four side lengths at the same Wilson coupling. -/
theorem cubeDeficit_doubling {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hSeed : cubeDeficit L β ≤ 1/30000) :
    0 ≤ cubeDeficit (2*L) β ∧ cubeDeficit (2*L) β ≤ 15000*(cubeDeficit L β)^2 := by
  let B (k : ℕ) := 2^(4+k)*logZ (cube L) β - logZ (nextBox L k) β
  let b := cubeDeficit L β
  have hb : B 0 = b := by
    have hz : nextBox L 0 = cube (2*L) := rfl
    change (2:ℝ)^4 * _ - logZ (nextBox L 0) β = _
    rw [hz]
    norm_num [b,cubeDeficit]
  have hb0 : 0 ≤ b := cubeDeficit_nonneg hL hβ
  have hsb : b ≤ 1/30000 := hSeed
  have hn (k : Fin 4) : ∀ i, 2 ≤ previousBox L k i := by
    rw [previousBox_eq_scaleAxes]
    exact scaleAxes_valid (fun _ => hL) _
  have hB (k : Fin 4) : axisDeficit (previousBox L k) β k ≤ B k.val := by
    have h := logZ_scaleAxes_le (n := cube L) (fun _ => hL) hβ
      (omittedAxis k ++ doublingList.take k.val)
    rw [← previousBox_eq_scaleAxes, length_previous] at h
    unfold axisDeficit B
    rw [doubleAxis_previousBox, show 4+k.val = (3+k.val)+1 by omega, pow_succ]
    linarith
  have hrec (k : Fin 4) :
      B (k.val+1) - 2*B k.val = axisDeficit (nextBox L k.val) β k := by
    unfold B axisDeficit
    rw [doubleAxis_nextBox, show 4+(k.val+1) = (4+k.val)+1 by omega, pow_succ]
    ring
  have advance (k : Fin 4) (hk : B k.val ≤ 3^k.val*b) :
      B (k.val+1) - 2*B k.val ≤ 16*(3^k.val*b)^2 := by
    have hu : axisDeficit (previousBox L k) β k ≤ 1/4 := by
      have hc : (3 : ℝ)^k.val ≤ 27 := by fin_cases k <;> norm_num
      have hl := mul_le_mul_of_nonneg_right hc hb0
      linarith [hB k, hk, hl]
    have hh := axisDeficit_doubling (hn k) hβ k hu
    rw [doubleAxis_previousBox] at hh
    rw [hrec]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (axisDeficit_nonneg (hn k) hβ k) ((hB k).trans hk) 2) (by norm_num))
  have h1 := advance 0 (by simp only [Fin.val_zero, hb, pow_zero, one_mul, le_refl])
  norm_num [hb] at h1
  have hB1 : B 1 ≤ 3*b := by
    nlinarith [mul_nonneg hb0 (show 0 ≤ 1-16*b by linarith)]
  have h2 := advance 1 (by simpa using hB1)
  norm_num at h2
  have hB2 : B 2 ≤ 9*b := by
    nlinarith [mul_nonneg hb0 (show 0 ≤ 3-144*b by linarith)]
  have h3 := advance 2 (by norm_num; exact hB2)
  norm_num at h3
  have hB3 : B 3 ≤ 27*b := by
    nlinarith [mul_nonneg hb0 (show 0 ≤ 9-1296*b by linarith)]
  have h4 := advance 3 (by norm_num; exact hB3)
  norm_num at h4
  have hf : cubeDeficit (2*L) β = B 4 - 16*b := by
    have he : nextBox L 4 = cube (2*(2*L)) := by
      funext i
      simp [nextBox, cube, i.isLt]
      omega
    unfold B b cubeDeficit
    rw [he]
    have hz : nextBox L 0 = cube (2*L) := rfl
    norm_num
    ring
  refine ⟨?_,?_⟩
  · have hh := logZ_scaleAxes_le (n := cube (2*L)) (fun _ => by unfold cube; omega) hβ doublingList
    have he : scaleAxes (cube (2*L)) doublingList = cube (2*(2*L)) := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hh
    exact sub_nonneg.mpr (by norm_num [doublingList] at hh; exact hh)
  · rw [hf]
    nlinarith [sq_nonneg b]


/-- A single cube comparison controls the physical transfer on the doubled
spatial cube at the original temporal period. -/
theorem enlargedSpatial_axisPurity_ge {L : ℕ} (hL : 2 ≤ L) {β : ℝ}
    (hβ : 0 ≤ β) :
    1-cubeDeficit L β ≤ axisPurity ![L,2*L,2*L,2*L] β 0 := by
  let n := previousBox L 0
  have hn : ∀ i, 2 ≤ n i := by
    unfold n
    rw [previousBox_eq_scaleAxes]
    exact scaleAxes_valid (fun _ => hL) _
  have hd : axisDeficit n β 0 ≤ cubeDeficit L β := by
    have h := logZ_scaleAxes_le (n := cube L) (fun _ => hL) hβ
      (omittedAxis 0 ++ doublingList.take (0 : Fin 4).val)
    rw [← previousBox_eq_scaleAxes, length_previous] at h
    have hshape : nextBox L 0 = cube (2*L) := rfl
    unfold n axisDeficit cubeDeficit
    rw [doubleAxis_previousBox, Fin.val_zero, hshape]
    norm_num at h
    linarith
  have hshape : n = ![L,2*L,2*L,2*L] := by
    funext i
    fin_cases i <;> rfl
  have hp : 0 < axisPurity n β 0 :=
    div_pos (partition_pos (doubleAxis_valid hn 0) β) (pow_pos (partition_pos hn β) _)
  rw [← hshape, ← Real.exp_log hp]
  have hlog : -cubeDeficit L β ≤ Real.log (axisPurity n β 0) := by
    rwa [axisDeficit_eq_neg_log hn, neg_le] at hd
  have hExp := Real.exp_le_exp.mpr hlog
  linarith [Real.add_one_le_exp (-cubeDeficit L β)]

/-- A successful seed at one cube propagates to every dyadic multiple.
The exponent doubles without changing the bare coupling. -/
theorem cubeDeficit_dyadic {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hSeed : cubeDeficit L β ≤ 1/30000) (j : ℕ) :
    0 ≤ cubeDeficit (2^j*L) β ∧
    15000*cubeDeficit (2^j*L) β ≤ (1/2 : ℝ)^(2^j : ℕ) := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    have h := logZ_scaleAxes_le (n := cube L) (fun _ => hL) hβ doublingList
    have he : scaleAxes (cube L) doublingList = cube (2*L) := by
      funext i
      fin_cases i <;> rfl
    rw [he] at h
    norm_num [doublingList] at h
    exact ⟨sub_nonneg.mpr h, by linarith⟩
  | succ j ih =>
    let l := 2^j*L
    let q : ℝ := (1/2 : ℝ)^(2^j : ℕ)
    have hlj : 2 ≤ l := by
      have h : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      exact hL.trans (by simpa only [one_mul] using Nat.mul_le_mul_right L h)
    have hq : q ≤ 1/2 := by
      have h : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      simpa only [pow_one] using pow_le_pow_of_le_one (show 0 ≤ (1/2 : ℝ) by norm_num)
        (show (1/2 : ℝ) ≤ 1 by norm_num) h
    have hseed : cubeDeficit l β ≤ 1/30000 := by
      have h := ih.2
      change 15000*cubeDeficit l β ≤ q at h
      linarith
    have step := cubeDeficit_doubling hlj hβ hseed
    have hEq : 2^(j+1)*L = 2*l := by unfold l; rw [pow_succ']; ring
    rw [hEq, show (2:ℕ)^(j+1) = 2^j*2 by rw [pow_succ], pow_mul]
    refine ⟨step.1,?_⟩
    change 15000*cubeDeficit (2*l) β ≤ q^2
    have hb : 0 ≤ 15000*cubeDeficit l β := mul_nonneg (by norm_num) ih.1
    have hsq := pow_le_pow_left₀ hb ih.2 2
    nlinarith [step.2, hsq]


/-- Sharp cube doubling: below `1/200` the deficit contracts as `D(2L) ≤ 100 D(L)^2`.
4D form of the 2D quadratic doubling `Δ(2n) ≤ 64 Δ²` (OpenAI O(4) preprint, Lemma 2.1 and
Prop. 2.2; O(3) continuum paper, Lemma 8.2). -/
theorem cubeDeficit_doubling_sharp {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hSeed : cubeDeficit L β ≤ 1/200) :
    0 ≤ cubeDeficit (2*L) β ∧ cubeDeficit (2*L) β ≤ 100*(cubeDeficit L β)^2 := by
  let B (k : ℕ) := 2^(4+k)*logZ (cube L) β - logZ (nextBox L k) β
  let b := cubeDeficit L β
  have hb : B 0 = b := by
    have hz : nextBox L 0 = cube (2*L) := rfl
    change (2:ℝ)^4 * _ - logZ (nextBox L 0) β = _
    rw [hz]
    norm_num [b,cubeDeficit]
  have hb0 : 0 ≤ b := cubeDeficit_nonneg hL hβ
  have hsb : b ≤ 1/200 := hSeed
  have hn (k : Fin 4) : ∀ i, 2 ≤ previousBox L k i := by
    rw [previousBox_eq_scaleAxes]
    exact scaleAxes_valid (fun _ => hL) _
  have hB (k : Fin 4) : axisDeficit (previousBox L k) β k ≤ B k.val := by
    have h := logZ_scaleAxes_le (n := cube L) (fun _ => hL) hβ
      (omittedAxis k ++ doublingList.take k.val)
    rw [← previousBox_eq_scaleAxes, length_previous] at h
    unfold axisDeficit B
    rw [doubleAxis_previousBox, show 4+k.val = (3+k.val)+1 by omega, pow_succ]
    linarith
  have hrec (k : Fin 4) :
      B (k.val+1) - 2*B k.val = axisDeficit (nextBox L k.val) β k := by
    unfold B axisDeficit
    rw [doubleAxis_nextBox, show 4+(k.val+1) = (4+k.val)+1 by omega, pow_succ]
    ring
  have advance (k : Fin 4) (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 9) (hk : B k.val ≤ c*b) :
      B (k.val+1) - 2*B k.val ≤ 2/3*(c*b)^2 := by
    have hu : axisDeficit (previousBox L k) β k ≤ 1/16 := by
      have hl := mul_le_mul hc hsb hb0 (by norm_num)
      linarith [hB k, hk, hl]
    have hh := axisDeficit_doubling_sharp (hn k) hβ k hu
    rw [doubleAxis_previousBox] at hh
    rw [hrec]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (axisDeficit_nonneg (hn k) hβ k) ((hB k).trans hk) 2) (by norm_num))
  have h1 := advance 0 1 (by norm_num) (by norm_num) (by simp only [Fin.val_zero, hb, one_mul, le_refl])
  norm_num [hb] at h1
  have hB1 : B 1 ≤ 201/100*b := by nlinarith [mul_le_mul_of_nonneg_left hsb hb0]
  have h2 := advance 1 (201/100) (by norm_num) (by norm_num) (by simpa using hB1)
  norm_num at h2
  have hB2 : B 2 ≤ 404/100*b := by nlinarith [mul_le_mul_of_nonneg_left hsb hb0]
  have h3 := advance 2 (404/100) (by norm_num) (by norm_num) (by norm_num at hB2 ⊢; exact hB2)
  norm_num at h3
  have hB3 : B 3 ≤ 814/100*b := by nlinarith [mul_le_mul_of_nonneg_left hsb hb0]
  have h4 := advance 3 (814/100) (by norm_num) (by norm_num) (by norm_num at hB3 ⊢; exact hB3)
  norm_num at h4
  have hf : cubeDeficit (2*L) β = B 4 - 16*b := by
    have he : nextBox L 4 = cube (2*(2*L)) := by
      funext i
      simp [nextBox, cube, i.isLt]
      omega
    unfold B b cubeDeficit
    rw [he]
    have hz : nextBox L 0 = cube (2*L) := rfl
    norm_num
    ring
  refine ⟨?_,?_⟩
  · have hh := logZ_scaleAxes_le (n := cube (2*L)) (fun _ => by unfold cube; omega) hβ doublingList
    have he : scaleAxes (cube (2*L)) doublingList = cube (2*(2*L)) := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hh
    exact sub_nonneg.mpr (by norm_num [doublingList] at hh; exact hh)
  · rw [hf]
    nlinarith [sq_nonneg b]

/-- A seed below `1/200` propagates to every dyadic multiple at the same coupling. -/
theorem cubeDeficit_dyadic_sharp {L : ℕ} (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β)
    (hSeed : cubeDeficit L β ≤ 1/200) (j : ℕ) :
    0 ≤ cubeDeficit (2^j*L) β ∧
    100*cubeDeficit (2^j*L) β ≤ (1/2 : ℝ)^(2^j : ℕ) := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul, pow_one]
    exact ⟨cubeDeficit_nonneg hL hβ, by linarith⟩
  | succ j ih =>
    let l := 2^j*L
    let q : ℝ := (1/2 : ℝ)^(2^j : ℕ)
    have hlj : 2 ≤ l := by
      have h : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      exact hL.trans (by simpa only [one_mul] using Nat.mul_le_mul_right L h)
    have hq : q ≤ 1/2 := by
      have h : 1 ≤ (2:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      simpa only [pow_one] using pow_le_pow_of_le_one (show 0 ≤ (1/2 : ℝ) by norm_num)
        (show (1/2 : ℝ) ≤ 1 by norm_num) h
    have hseed : cubeDeficit l β ≤ 1/200 := by
      have h := ih.2
      change 100*cubeDeficit l β ≤ q at h
      linarith
    have step := cubeDeficit_doubling_sharp hlj hβ hseed
    have hEq : 2^(j+1)*L = 2*l := by unfold l; rw [pow_succ']; ring
    rw [hEq, show (2:ℕ)^(j+1) = 2^j*2 by rw [pow_succ], pow_mul]
    refine ⟨step.1,?_⟩
    change 100*cubeDeficit (2*l) β ≤ q^2
    have hb : 0 ≤ 100*cubeDeficit l β := mul_nonneg (by norm_num) ih.1
    have hsq := pow_le_pow_left₀ hb ih.2 2
    nlinarith [step.2, hsq]

#print axioms cubeDeficit_dyadic
#print axioms enlargedSpatial_axisPurity_ge
#print axioms cubeDeficit_doubling
#print axioms axisPurity_step

/-- Increasing the thermal period decreases the log of the partition per time slice. -/
private theorem thermal_log_stretch {ι : Type*} {E : ι → ℝ} {r s : ℝ}
    (hr : 0 < r) (hrs : r ≤ s) (hrZ : 0 < Zth E r) (hsZ : 0 < Zth E s)
    (hrsum : Summable fun i => Real.exp (-(r*E i)))
    (hssum : Summable fun i => Real.exp (-(s*E i))) :
    Real.log (Zth E s) ≤ (s/r)*Real.log (Zth E r) := by
  have hp : 1 ≤ s/r := (le_div_iff₀ hr).2 (by simpa using hrs)
  let C := (Zth E r) ^ (s/r)
  have hC : 0 < C := Real.rpow_pos_of_pos hrZ _
  have hterm (i : ι) : Real.exp (-(s*E i)) / C ≤ Real.exp (-(r*E i)) / Zth E r := by
    have hle : Real.exp (-(r*E i)) ≤ Zth E r :=
      hrsum.le_tsum i (fun j _ => Real.exp_nonneg _)
    have hOne : Real.exp (-(r*E i)) / Zth E r ≤ 1 :=
      (div_le_iff₀ hrZ).2 (by simpa using hle)
    have he : Real.exp (-(s*E i)) = Real.exp (-(r*E i)) ^ (s/r) := by
      rw [← Real.exp_mul]
      congr 1
      field_simp [hr.ne']
    rw [he, show C = (Zth E r) ^ (s/r) from rfl, ← Real.div_rpow (Real.exp_nonneg _) hrZ.le]
    exact Real.rpow_le_self_of_le_one (by positivity) hOne hp
  have hsum := (hssum.div_const C).tsum_le_tsum hterm (hrsum.div_const (Zth E r))
  rw [tsum_div_const, tsum_div_const] at hsum
  change Zth E s / C ≤ Zth E r / Zth E r at hsum
  rw [div_self hrZ.ne'] at hsum
  have hh : Zth E s ≤ C := by simpa using (div_le_iff₀ hC).1 hsum
  exact (Real.log_le_log hsZ hh).trans_eq (Real.log_rpow hrZ _)

private theorem update_valid {n : Lengths} (hn : ∀ j, 2 ≤ n j)
    (i : Fin 4) {s : ℕ} (hs : n i ≤ s) : ∀ j, 2 ≤ Function.update n i s j := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using (hn i).trans hs
  · simpa only [Function.update_of_ne hj] using hn j

private theorem rotate_update (n : Lengths) (i : Fin 4) (s : ℕ) :
    rotate (Function.update n (i+1) s) = Function.update (rotate n) i s := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [rotate, Function.update_self]
  · have h' : j+1 ≠ i+1 := fun hEq => h (add_right_cancel hEq)
    simp only [rotate, Function.update_of_ne h, Function.update_of_ne h']

private theorem logZ_stretch_zero {n : Lengths} (hn : ∀ i, 2 ≤ n i) {β : ℝ} (hβ : 0 ≤ β)
    {s : ℕ} (hs : n 0 ≤ s) :
    logZ (Function.update n 0 s) β ≤ ((s : ℝ)/n 0)*logZ n β := by
  let R := n 0
  let X := n 1
  let Y := n 2
  let Z := n 3
  have hR : 2 ≤ R := hn 0
  have hS : 2 ≤ s := hR.trans hs
  letI : NeZero R := ⟨by omega⟩
  letI : NeZero s := ⟨by omega⟩
  letI : NeZero X := ⟨by have := hn 1; omega⟩
  letI : NeZero Y := ⟨by have := hn 2; omega⟩
  letI : NeZero Z := ⟨by have := hn 3; omega⟩
  let S := spatialTorusRect3D X Y Z
  let V := MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap.canonicalPrincipalEigenpair S β
  let E := physExcitationEnergy S hβ V
  have hpart : partition n β = Zth E R * V.r0^R := by
    rw [partition, dif_pos hn]
    exact boxWilsonZ_eq_physicalTrace hR (hn 1) (hn 2) (hn 3) hβ V
  have hpartS : partition (Function.update n 0 s) β = Zth E s * V.r0^s := by
    rw [partition, dif_pos (update_valid hn 0 hs)]
    simp only [Function.update_self,
      Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    exact boxWilsonZ_eq_physicalTrace hS (hn 1) (hn 2) (hn 3) hβ V
  have hr := physZth_eq_normalized_seamGauge S hβ V R hR
  have hss := physZth_eq_normalized_seamGauge S hβ V s hS
  have hrpos : 0 < Zth E R := zero_lt_one.trans_le hr.2.2
  have hspos : 0 < Zth E s := zero_lt_one.trans_le hss.2.2
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have h := thermal_log_stretch hRpos (by exact_mod_cast hs) hrpos hspos hr.1 hss.1
  unfold logZ
  rw [hpartS, hpart, Real.log_mul hspos.ne' (pow_ne_zero _ V.r0_pos.ne'),
    Real.log_mul hrpos.ne' (pow_ne_zero _ V.r0_pos.ne'), Real.log_pow, Real.log_pow]
  change _ ≤ ((s : ℝ)/R)*_
  have he : ((s : ℝ)/R)*((R : ℝ)*Real.log V.r0) = (s : ℝ)*Real.log V.r0 := by
    field_simp [hRpos.ne']
  rw [mul_add, he]
  exact add_le_add_left h _

private theorem logZ_stretch {n : Lengths} (hn : ∀ i, 2 ≤ n i) {β : ℝ} (hβ : 0 ≤ β)
    (i : Fin 4) {s : ℕ} (hs : n i ≤ s) :
    logZ (Function.update n i s) β ≤ ((s : ℝ)/n i)*logZ n β := by
  let P (n : Lengths) (i : Fin 4) := logZ (Function.update n i s) β ≤ ((s : ℝ)/n i)*logZ n β
  have hv {a : Lengths} (ha : ∀ j, 2 ≤ a j) : ∀ j, 2 ≤ rotate a j := fun j => ha (j+1)
  have step (a : Lengths) (ha : ∀ j, 2 ≤ a j) (j : Fin 4) (hj : a (j+1) ≤ s) :
      P (rotate a) j → P a (j+1) := by
    unfold P logZ
    rw [← rotate_update, partition_rotate (update_valid ha (j+1) hj), partition_rotate ha]
    exact id
  fin_cases i
  · exact logZ_stretch_zero hn hβ hs
  · exact step n hn 0 hs (logZ_stretch_zero (hv hn) hβ hs)
  · exact step n hn 1 hs (step _ (hv hn) 0 hs (logZ_stretch_zero (hv (hv hn)) hβ hs))
  · exact step n hn 2 hs (step _ (hv hn) 1 hs (step _ (hv (hv hn)) 0 hs
      (logZ_stretch_zero (hv (hv (hv hn))) hβ hs)))

private theorem logZ_stretch_spatial {T r s : ℕ} (hT : 2 ≤ T) (hr : 2 ≤ r)
    (hrs : r ≤ s) {β : ℝ} (hβ : 0 ≤ β) :
    logZ ![T,s,s,s] β ≤ ((s : ℝ)/r)^3 * logZ ![T,r,r,r] β := by
  have hs := hr.trans hrs
  have h1v (i : Fin 4) : 2 ≤ (![T,r,r,r] : Lengths) i := by fin_cases i <;> assumption
  have h2v (i : Fin 4) : 2 ≤ (![T,s,r,r] : Lengths) i := by fin_cases i <;> assumption
  have h3v (i : Fin 4) : 2 ≤ (![T,s,s,r] : Lengths) i := by fin_cases i <;> assumption
  have he1 : Function.update (![T,r,r,r] : Lengths) (1 : Fin 4) s = ![T,s,r,r] := by
    funext j
    fin_cases j <;> rfl
  have he2 : Function.update (![T,s,r,r] : Lengths) (2 : Fin 4) s = ![T,s,s,r] := by
    funext j
    fin_cases j <;> rfl
  have he3 : Function.update (![T,s,s,r] : Lengths) (3 : Fin 4) s = ![T,s,s,s] := by
    funext j
    fin_cases j <;> rfl
  let q := (s : ℝ)/r
  have hq : 0 ≤ q := by positivity
  have h1 : logZ ![T,s,r,r] β ≤ q * logZ ![T,r,r,r] β := by
    simpa only [he1, q, show (![T,r,r,r] : Lengths) (1 : Fin 4) = r from rfl] using logZ_stretch h1v hβ 1 hrs
  have h2 : logZ ![T,s,s,r] β ≤ q * logZ ![T,s,r,r] β := by
    simpa only [he2, q, show (![T,s,r,r] : Lengths) (2 : Fin 4) = r from rfl] using logZ_stretch h2v hβ 2 hrs
  have h3 : logZ ![T,s,s,s] β ≤ q * logZ ![T,s,s,r] β := by
    simpa only [he3, q, show (![T,s,s,r] : Lengths) (3 : Fin 4) = r from rfl] using logZ_stretch h3v hβ 3 hrs
  calc
    _ ≤ q * (q * (q * logZ ![T,r,r,r] β)) :=
      h3.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 hq)) hq)
    _ = _ := by change _ = q^3 * _; ring

/-- Log partition per site of the isotropic Wilson four-torus. -/
def cubePressureDensity (L : ℕ) (β : ℝ) :=
  Real.log (partition (cube L) β) / (L : ℝ)^4

/-- Stretching all four axes at fixed coupling decreases the pressure per site,
including when the larger side is not a multiple of the smaller one. -/
theorem cubePressureDensity_antitone {r s : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    {β : ℝ} (hβ : 0 ≤ β) : cubePressureDensity s β ≤ cubePressureDensity r β := by
  let q := (s : ℝ)/r
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hv (k : ℕ) : (![k,k,k,k] : Lengths) = cube k := by
    funext i; fin_cases i <;> rfl
  have hu : Function.update (cube r) 0 s = ![s,r,r,r] := by
    funext i; fin_cases i <;> rfl
  have ht := logZ_stretch_zero (n := cube r) (fun _ => hr) hβ (s := s) hrs
  rw [hu] at ht
  have h := (logZ_stretch_spatial (hr.trans hrs) hr hrs hβ).trans
    (mul_le_mul_of_nonneg_left ht (pow_nonneg hq 3))
  rw [hv] at h
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hs0 : (0 : ℝ) < s := hr0.trans_le (by exact_mod_cast hrs)
  change logZ (cube s) β / (s:ℝ)^4 ≤ logZ (cube r) β / (r:ℝ)^4
  refine (div_le_div_of_nonneg_right h (pow_nonneg hs0.le 4)).trans_eq ?_
  change ((s:ℝ)/r)^3 * ((s/r)*logZ (cube r) β) / (s:ℝ)^4 = _
  field_simp

/-- Intermediate volumes obey the same one-box purity bound at temporal length L. -/
theorem betweenSpatial_axisPurity_ge {L l : ℕ} (hL : 2 ≤ L) (hl : L ≤ l) (hl' : l ≤ 2*L)
    {β : ℝ} (hβ : 0 ≤ β) :
    1-cubeDeficit L β ≤ axisPurity ![L,l,l,l] β 0 := by
  let n : Lengths := ![L,l,l,l]
  have hl2 := hL.trans hl
  have hL2 : 2 ≤ 2*L := by omega
  have hn (i : Fin 4) : 2 ≤ n i := by fin_cases i <;> assumption
  have hcube (u : ℕ) : (![u,u,u,u] : Lengths) = cube u := by
    funext i
    fin_cases i <;> rfl
  have hds : doubleAxis n 0 = ![2*L,l,l,l] := by
    funext i
    fin_cases i <;> rfl
  have hsmall := logZ_stretch_spatial hL hL hl hβ
  have hlarge := logZ_stretch_spatial hL2 hl2 hl' hβ
  rw [hcube] at hsmall hlarge
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hqPos : 0 ≤ ((l : ℝ) / (2*(L : ℝ)))^3 := by positivity
  have hqOne : ((l : ℝ) / (2*(L : ℝ)))^3 ≤ 1 := by
    have h : (l : ℝ) ≤ 2*(L : ℝ) := by exact_mod_cast hl'
    have hs : (l : ℝ) / (2*(L : ℝ)) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by simpa using h)
    simpa using pow_le_pow_left₀ (show 0 ≤ (l : ℝ) / (2*(L : ℝ)) by positivity) hs 3
  let q := ((l : ℝ)/(2*(L : ℝ)))^3
  have he1 : ((l : ℝ)/L)^3 = 8*q := by unfold q; field_simp [hLpos.ne']; ring
  have he2 : q * (((2*L : ℕ) : ℝ)/l)^3 = 1 := by
    unfold q
    push_cast
    field_simp [hLpos.ne', hlpos.ne']
  rw [he1] at hsmall
  have hlarge' := mul_le_mul_of_nonneg_left hlarge hqPos
  rw [← mul_assoc, he2, one_mul] at hlarge'
  have hbound : axisDeficit n β 0 ≤ q*cubeDeficit L β := by
    rw [axisDeficit, hds, cubeDeficit]
    change 2*logZ ![L,l,l,l] β - logZ ![2*L,l,l,l] β ≤ _
    linarith only [hsmall, hlarge']
  have hD0 := (axisDeficit_nonneg hn hβ 0).trans hbound
  have hD : 0 ≤ cubeDeficit L β := by
    by_contra! h
    have hq : 0 < q := by positivity
    exact (not_lt_of_ge hD0) (mul_neg_of_pos_of_neg hq h)
  have hd := hbound.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hqOne hD)
  have hp : 0 < axisPurity n β 0 :=
    div_pos (partition_pos (doubleAxis_valid hn 0) β) (pow_pos (partition_pos hn β) _)
  rw [← show n = ![L,l,l,l] from rfl, ← Real.exp_log hp]
  have hlog : -cubeDeficit L β ≤ Real.log (axisPurity n β 0) := by
    rwa [axisDeficit_eq_neg_log hn, neg_le] at hd
  linarith [Real.exp_le_exp.mpr hlog, Real.add_one_le_exp (-cubeDeficit L β)]

theorem dyadic_bracket {L l : ℕ} (hL : 0 < L) (hl : L ≤ l) :
    ∃ j : ℕ, 2^j*L ≤ l ∧ l ≤ 2*(2^j*L) := by
  have aux (m : ℕ) (hm : l ≤ 2^(m+1)*L) : ∃ j : ℕ, 2^j*L ≤ l ∧ l ≤ 2*(2^j*L) := by
    induction m with
    | zero =>
      exact ⟨0, by simpa using hl, by simpa using hm⟩
    | succ m ih =>
      by_cases h : l ≤ 2^(m+1)*L
      · exact ih h
      · exact ⟨m+1, by omega, by simpa only [pow_succ', mul_assoc] using hm⟩
  apply aux l
  calc
    l ≤ 2^(l+1) := (Nat.le_succ l).trans (Nat.le_of_lt (l+1).lt_two_pow_self)
    _ ≤ 2^(l+1)*L := Nat.le_mul_of_pos_right _ hL

private theorem cube_axisPurity_eq_allLinks {l T : ℕ} [NeZero l] [NeZero T] [NeZero (2*T)]
    (hl : 2 ≤ l) (hT : 2 ≤ T) (β : ℝ) :
    axisPurity ![T,l,l,l] β 0 =
      allLinksZ (spatialTorus3D l) β (2*T) / (allLinksZ (spatialTorus3D l) β T)^2 := by
  have hp := spatialTorus3D_p0_injective l
  have hbox {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
      partition ![r,l,l,l] β = allLinksZ (spatialTorus3D l) β r := by
    have hn (i : Fin 4) : 2 ≤ (![r,l,l,l] : Lengths) i := by fin_cases i <;> assumption
    rw [partition, dif_pos hn]
    change boxWilsonZ r l l l hr hl hl hl β = _
    unfold boxWilsonZ
    rw [box_partition_eq hr hl hl hl, allLinksZ,
      MathIR.YM.SU2PeriodicAllLinksHaarBridge.wilsonZ_perLink_eq_full4DPeriodicWilsonPartition
        (spatialTorus3D l) r hp]
    rfl
  have he : doubleAxis (![T,l,l,l] : Lengths) 0 = ![2*T,l,l,l] := by
    funext i
    fin_cases i <;> rfl
  rw [axisPurity, he, hbox (show 2 ≤ 2*T by omega), hbox hT]

/-- A fixed-physical-size seed below `1/200` bounds every excited energy
on all larger spatial tori at the same bare coupling. 4D form of the gap conclusion of the
2D finite-volume criterion (OpenAI O(4) preprint, Prop. 2.2; O(3) continuum paper, Prop. 8.3). -/
theorem physicalGap_of_cubeDeficit_sharp {L l : ℕ} [NeZero l] (hL : 2 ≤ L) (hl : L ≤ l)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) (hSeed : cubeDeficit L β ≤ 1/200)
    (V : PrincipalEigenpair (spatialTorus3D l) β) :
    let M := Real.log 2 / (a*L)
    ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
      M ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / a := by
  obtain ⟨j, hj, hj'⟩ := dyadic_bracket (by omega : 0 < L) hl
  let T := 2^j*L
  have hT : 2 ≤ T := hL.trans (Nat.le_mul_of_pos_left L (by positivity))
  letI : NeZero T := ⟨by omega⟩
  letI : NeZero (2*T) := ⟨by omega⟩
  let M := Real.log 2 / (a*L)
  let q := (1/2 : ℝ)^(2^j : ℕ)
  have hM : 0 < M := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hqEq : Real.exp (-((T : ℝ)*(a*M))) = q := by
    have hLpos : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have he : -((T : ℝ)*(a*M)) = (↑(2^j : ℕ) : ℝ)*(-Real.log 2) := by
      unfold T M
      rw [Nat.cast_mul]
      field_simp [ha.ne', hLpos]
    rw [he, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    simp only [q, one_div]
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htwo : twoLevelPurity q ≤ 1-q/2 := by
    unfold twoLevelPurity
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hq1),
      mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq1)]
  have hsmall := (cubeDeficit_dyadic_sharp hL hβ hSeed j).2
  change 100*cubeDeficit T β ≤ q at hsmall
  have hp := betweenSpatial_axisPurity_ge hT hj hj' hβ
  rw [cube_axisPurity_eq_allLinks (hL.trans hl) hT] at hp
  let S := spatialTorus3D l
  have hp0 := spatialTorus3D_p0_injective l
  have hpQ : twoLevelPurity q ≤ allLinksZ S β (2*T) / (allLinksZ S β T)^2 :=
    htwo.trans (by linarith)
  apply allLinksZ_purity_gap_in_physical_units S hp0 hβ V T hT ha hM
  rwa [hqEq]

/-- A fixed-physical-size seed bounds every excited energy
on all larger spatial tori at the same bare coupling. -/
theorem physicalGap_of_cubeDeficit {L l : ℕ} [NeZero l] (hL : 2 ≤ L) (hl : L ≤ l)
    {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) (hSeed : cubeDeficit L β ≤ 1/30000)
    (V : PrincipalEigenpair (spatialTorus3D l) β) :
    let M := Real.log 2 / (a*L)
    ∀ k : physPosIdx (spatialTorus3D l) hβ, k ≠ physZeroIdx (spatialTorus3D l) hβ V →
      M ≤ physExcitationEnergy (spatialTorus3D l) hβ V k / a :=
  physicalGap_of_cubeDeficit_sharp hL hl hβ ha (hSeed.trans (by norm_num)) V

#print axioms betweenSpatial_axisPurity_ge
#print axioms physicalGap_of_cubeDeficit
#print axioms physicalGap_of_cubeDeficit_sharp


private theorem logZ_stretch_rectangle {T R l s : ℕ} (hT : 2 ≤ T) (hl : 2 ≤ l)
    (hTR : T ≤ R) (hls : l ≤ s) {β : ℝ} (hβ : 0 ≤ β) :
    logZ ![R,s,s,s] β ≤ ((R : ℝ)/T)*((s : ℝ)/l)^3*logZ ![T,l,l,l] β := by
  have hs := hl.trans hls
  have hv (i : Fin 4) : 2 ≤ (![T,s,s,s] : Lengths) i := by fin_cases i <;> assumption
  have he : Function.update (![T,s,s,s] : Lengths) (0 : Fin 4) R = ![R,s,s,s] := by
    funext i
    fin_cases i <;> rfl
  have ht : logZ ![R,s,s,s] β ≤ ((R : ℝ)/T)*logZ ![T,s,s,s] β := by
    simpa only [he, show (![T,s,s,s] : Lengths) (0 : Fin 4) = T from rfl]
      using logZ_stretch hv hβ 0 hTR
  exact ht.trans ((mul_le_mul_of_nonneg_left (logZ_stretch_spatial hT hl hls hβ)
    (by positivity : 0 ≤ (R : ℝ)/T)).trans_eq (by ring))

private theorem axisDeficit_aspect_four {L R l : ℕ} (hL : 2 ≤ L) (hR : L ≤ R)
    (hl : L ≤ l) (hR' : R ≤ 2*L) (hl' : l ≤ 4*L) {β : ℝ} (hβ : 0 ≤ β)
    (hD : 0 ≤ 16*cubeDeficit L β + cubeDeficit (2*L) β) :
    axisDeficit ![R,l,l,l] β 0 ≤ 16*cubeDeficit L β + cubeDeficit (2*L) β := by
  let n : Lengths := ![R,l,l,l]
  have hR2 : 2 ≤ 2*R := by omega
  have hl2 := hL.trans hl
  have hcube (k : ℕ) : (![k,k,k,k] : Lengths) = cube k := by funext i; fin_cases i <;> rfl
  have hds : doubleAxis n 0 = ![2*R,l,l,l] := by funext i; fin_cases i <;> rfl
  have hsmall := logZ_stretch_rectangle hL hL hR hl hβ
  have hlarge := logZ_stretch_rectangle hR2 hl2 (show 2*R ≤ 4*L by omega) hl' hβ
  rw [hcube] at hsmall hlarge
  have hLc : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hRc : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlc : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  let q := ((R : ℝ)/L)*((l : ℝ)/L)^3 / 128
  have hq0 : 0 ≤ q := by positivity
  have hqr : (R : ℝ)/L ≤ 2 := by
    apply (div_le_iff₀ hLc).2
    exact_mod_cast hR'
  have hql : (l : ℝ)/L ≤ 4 := by
    apply (div_le_iff₀ hLc).2
    exact_mod_cast hl'
  have hq1 : q ≤ 1 := by
    unfold q
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 128)).2
    calc
      _ ≤ 2 * 4^3 := mul_le_mul hqr (pow_le_pow_left₀ (by positivity) hql 3)
        (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hq256 : ((R : ℝ)/L)*((l : ℝ)/L)^3 * 2 = 256*q := by unfold q; ring
  have hqInv : q * ((((4*L : ℕ) : ℝ)/(2*R : ℕ))*(((4*L : ℕ) : ℝ)/l)^3) = 1 := by
    unfold q
    push_cast
    field_simp [hLc.ne', hRc.ne', hlc.ne']
    norm_num
  have hsmall' := mul_le_mul_of_nonneg_right hsmall (by norm_num : (0 : ℝ) ≤ 2)
  rw [mul_assoc, mul_comm (logZ (cube L) β) 2, ← mul_assoc, hq256] at hsmall'
  have hlarge' := mul_le_mul_of_nonneg_left hlarge hq0
  rw [← mul_assoc, hqInv, one_mul] at hlarge'
  have hDs : 16*cubeDeficit L β + cubeDeficit (2*L) β =
      256*logZ (cube L) β - logZ (cube (4*L)) β := by
    unfold cubeDeficit
    rw [show 2*(2*L) = 4*L by omega]
    ring
  have hd : axisDeficit n β 0 ≤ q*(16*cubeDeficit L β + cubeDeficit (2*L) β) := by
    rw [axisDeficit, hds, hDs]
    change 2*logZ ![R,l,l,l] β - logZ ![2*R,l,l,l] β ≤ _
    linarith only [hsmall', hlarge']
  exact hd.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hq1 hD)

/-- The same fixed-size seed controls the excited trace on a shortened cylinder.
The earlier temporal length must be at least half the spatial side. -/
theorem shorter_excZ_of_cubeDeficit_sharp {L l R : ℕ} [NeZero l] [NeZero R]
    (hL : 2 ≤ L) (hLR : L ≤ R) (hRl : R ≤ l) (hlR : l ≤ 2*R)
    {β : ℝ} (hβ : 0 ≤ β) (hSeed : cubeDeficit L β ≤ 1/200)
    (V : PrincipalEigenpair (spatialTorus3D l) β) :
    excZ (physExcitationEnergy (spatialTorus3D l) hβ V) R
        (physZeroIdx (spatialTorus3D l) hβ V) ≤
      Real.exp (-((R : ℝ)*Real.log 2/(2*L))) := by
  obtain ⟨j, hj, hj'⟩ := dyadic_bracket (by omega : 0 < L) hLR
  let T := 2^j*L
  have hT : 2 ≤ T := hL.trans (Nat.le_mul_of_pos_left L (by positivity))
  have hR : 2 ≤ R := hL.trans hLR
  have hl : 2 ≤ l := hR.trans hRl
  letI : NeZero (2*R) := ⟨by omega⟩
  let n : Lengths := ![R,l,l,l]
  have hn (i : Fin 4) : 2 ≤ n i := by fin_cases i <;> assumption
  have h0 := cubeDeficit_dyadic_sharp hL hβ hSeed j
  have h1 := cubeDeficit_dyadic_sharp hL hβ hSeed (j+1)
  let q := (1/2 : ℝ)^(2^j : ℕ)
  change 0 ≤ cubeDeficit T β ∧ 100*cubeDeficit T β ≤ q at h0
  have heT : 2^(j+1)*L = 2*T := by unfold T; rw [pow_succ']; ring
  have heq : (1/2 : ℝ)^(2^(j+1) : ℕ) = q^2 := by
    rw [pow_succ (2 : ℕ), pow_mul]
  rw [heT, heq] at h1
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htwo : twoLevelPurity q ≤ 1-q/2 := by
    unfold twoLevelPurity
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hq1),
      mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hq1)]
  have hsum : 0 ≤ 16*cubeDeficit T β+cubeDeficit (2*T) β := by linarith [h0.1,h1.1]
  have hl4 : l ≤ 4*T := by change R ≤ 2*T at hj'; omega
  have hd := axisDeficit_aspect_four hT hj (hj.trans hRl) hj' hl4 hβ hsum
  have hdq : axisDeficit n β 0 ≤ q/2 := by
    have hq2 := mul_le_mul_of_nonneg_left hq1 hq0
    linarith [h0.2, h1.2]
  have hp : 0 < axisPurity n β 0 :=
    div_pos (partition_pos (doubleAxis_valid hn 0) β) (pow_pos (partition_pos hn β) _)
  have hpq : twoLevelPurity q ≤ axisPurity n β 0 := by
    have hlog : -(q/2) ≤ Real.log (axisPurity n β 0) := by
      rwa [axisDeficit_eq_neg_log hn, neg_le] at hdq
    refine htwo.trans ?_
    linarith [Real.add_one_le_exp (-(q/2)), Real.exp_le_exp.mpr hlog, Real.exp_log hp]
  have hqEq : q = Real.exp (-(↑(2^j : ℕ) * Real.log 2)) := by
    rw [neg_mul_eq_mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    simp only [q, one_div]
  have hqLt : q < 1 := by
    rw [hqEq]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (by positivity) (Real.log_pos (by norm_num))))
  have htrace := (allLinksZ_purity_controls_excitation (spatialTorus3D l)
    (spatialTorus3D_p0_injective l) hβ V R hR hq0 hqLt
    (by rwa [← cube_axisPurity_eq_allLinks hl hR])).1
  refine htrace.trans ?_
  rw [hqEq]
  apply Real.exp_le_exp.mpr
  have hLc : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hRc : (R : ℝ) ≤ 2*↑(2^j : ℕ)*(L : ℝ) := by
    change R ≤ 2*(2^j*L) at hj'
    rw [mul_assoc]
    exact_mod_cast hj'
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx := mul_le_mul_of_nonneg_right hRc hlog.le
  have hy : (R : ℝ)*Real.log 2/(2*L) ≤ ↑(2^j : ℕ)*Real.log 2 :=
    (div_le_iff₀ (by positivity)).2 (by linarith only [hx])
  linarith only [hy]

/-- The same fixed-size seed controls the excited trace on a shortened cylinder.
The earlier temporal length must be at least half the spatial side. -/
theorem shorter_excZ_of_cubeDeficit {L l R : ℕ} [NeZero l] [NeZero R]
    (hL : 2 ≤ L) (hLR : L ≤ R) (hRl : R ≤ l) (hlR : l ≤ 2*R)
    {β : ℝ} (hβ : 0 ≤ β) (hSeed : cubeDeficit L β ≤ 1/30000)
    (V : PrincipalEigenpair (spatialTorus3D l) β) :
    excZ (physExcitationEnergy (spatialTorus3D l) hβ V) R
        (physZeroIdx (spatialTorus3D l) hβ V) ≤
      Real.exp (-((R : ℝ)*Real.log 2/(2*L))) :=
  shorter_excZ_of_cubeDeficit_sharp hL hLR hRl hlR hβ (hSeed.trans (by norm_num)) V

#print axioms shorter_excZ_of_cubeDeficit
#print axioms shorter_excZ_of_cubeDeficit_sharp
#print axioms cubeDeficit_doubling_sharp
#print axioms cubeDeficit_dyadic_sharp
#print axioms axisPurity_step_sharp

end MathIR.YM.SU2WilsonBoxPurity
