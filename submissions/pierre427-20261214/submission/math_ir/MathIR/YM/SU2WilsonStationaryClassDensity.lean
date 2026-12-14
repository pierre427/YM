import MathIR.YM.SU2WilsonStationaryTemporalDefect
import MathIR.YM.SU2WilsonWindingLongJumpLower
import Mathlib.Data.Finset.Powerset

/-!
# Joint defects in a spatial Wilson chessboard class

Disseminate the same selected spatial plaquettes across the even temporal
slices. The stationary two-slice trace bound and positive transfer then
give joint defect tails under the native stationary slice law.
-/

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward (halfReTr)
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2BlockedChessboardDyadicLink (twoSlice_event_probability_le_of_tail)
open MathIR.YM.SU2SlabConfined4DBlocking (slabPathMeasure)
open MathIR.YM.SU2ThreeSliceWeightedIMSGradient (twoSliceLaw)
open MathIR.YM.SU2MultiSliceFiberTemporalGain (doobKernelPow)
open MathIR.YM.SU2ToronCapTwoTime (stationaryPairLaw stationaryPairLaw_real_prod)
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonStationaryTemporalDefect (map_slabPathMeasure_one_eq_twoSliceLaw)
open MathIR.YM.SU2WilsonWindingLongJumpLower (sq_real_measure_le_rectangleFlow_of_nonneg)
open MathIR.YM.VacuumThreeSliceLawWitness (doobKernelK)

namespace MathIR.YM.SU2WilsonStationaryClassDensity

noncomputable section

variable {m : ℕ} [NeZero (2*m)] [NeZero (2*(2*m))] {β : ℝ}
local notation "L" => (2 * (2 * m))
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- The spatial index in a single orientation and transverse parity class. -/
abbrev SpatialClassIdx (m : ℕ) := ZMod (2*(2*m)) × ZMod (2*(2*m)) × ZMod (2*m)

/-- The spatial plaquette at a class index, independent of temporal period. -/
def spatialClassPlaq (o : Fin 3) (c : Fin 2) (x : SpatialClassIdx m) :
    (spatialTorus3D L).Plaq :=
  (classPlaq m 1 o c 0 (x.1, x.2.1, x.2.2, 0)).2

/-- All selected members of one spatial class exceed the defect threshold. -/
def classAllBad (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (ε : ℝ) :
    Set Cfg := {U | ∀ x ∈ Q, U ∈ badSliceSet {spatialClassPlaq o c x} ε}

theorem measurableSet_classAllBad (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m))
    (ε : ℝ) : MeasurableSet (classAllBad o c Q ε) := by
  change MeasurableSet {U : Cfg | ∀ x ∈ Q, U ∈ badSliceSet {spatialClassPlaq o c x} ε}
  simp only [setOf_forall]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun _ => measurableSet_badSliceSet _ _

private theorem prod_classBadPlaq_eq_indicator {n : ℕ} [NeZero (2*(2*n))]
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (ε : ℝ)
    (U : TempCfg L n) (t : ZMod (2*(2*n))) :
    (∏ x ∈ Q, indBadPlaq t (spatialClassPlaq o c x) ε U) =
      (classAllBad o c Q ε).indicator (fun _ => (1 : ℝ)) (tempSlice U t) := by
  classical
  by_cases h : tempSlice U t ∈ classAllBad o c Q ε
  · rw [Set.indicator_of_mem h]
    apply Finset.prod_eq_one
    intro x hx
    have hBad := h x hx
    have hd : ε < 1 - halfReTr (plaqHolonomy S (tempSlice U t) (spatialClassPlaq o c x)) := by
      simpa [badSliceSet] using hBad
    exact if_pos hd
  · rw [Set.indicator_of_notMem h]
    change ¬ (∀ x ∈ Q, tempSlice U t ∈ badSliceSet {spatialClassPlaq o c x} ε) at h
    push Not at h
    obtain ⟨x, hx, hBad⟩ := h
    refine Finset.prod_eq_zero hx ?_
    have hd : ¬ ε < 1 - halfReTr (plaqHolonomy S (tempSlice U t) (spatialClassPlaq o c x)) := by
      simpa [badSliceSet] using hBad
    exact if_neg hd

/-- Even-time stationary marks embed in the anisotropic spatial class
with exactly one temporal tag per selected mark and even slice. -/
theorem even_classAllBad_eq_classProduct {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))]
    (ε : ℝ) (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) :
    ∃ Ω : Finset (Idx4 (2*m) (2*m) m n), Ω.card = (2*n) * Q.card ∧
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n),
        (classAllBad o c Q ε).indicator (fun _ => (1 : ℝ))
          (tempSlice U (parityEmbed n 0 j))) =
        tempGaugeExpect L β n (fun U => ∏ idx ∈ Ω,
          indBadPlaq (classPlaq m n o c 0 idx).1 (classPlaq m n o c 0 idx).2 ε U) := by
  classical
  let f : (ZMod (2*n) × SpatialClassIdx m) ≃ Idx4 (2*m) (2*m) m n :=
    { toFun := fun x => (x.2.1, x.2.2.1, x.2.2.2, x.1)
      invFun := fun x => (x.2.2.2, x.1, x.2.1, x.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Ω := ((Finset.univ : Finset (ZMod (2*n))).product Q).map f.toEmbedding
  have hCard : Ω.card = (2*n) * Q.card := by
    simp [Ω, ZMod.card]
  refine ⟨Ω, hCard, ?_⟩
  congr 1
  funext U
  simp_rw [← prod_classBadPlaq_eq_indicator o c Q ε U]
  rw [Finset.prod_map]
  symm
  let g (y : ZMod (2*n) × SpatialClassIdx m) :=
    indBadPlaq (classPlaq m n o c 0 (f y)).1 (classPlaq m n o c 0 (f y)).2 ε U
  calc
    _ = ∏ j : ZMod (2*n), ∏ x ∈ Q, g (j, x) := Finset.prod_product _ _ g
    _ = _ := ?_
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro x _
  have heq : classPlaq m n o c 0 (f (j, x)) = (parityEmbed n 0 j, spatialClassPlaq o c x) := by
    fin_cases o <;> rfl
  simp only [g, heq]

/-- Dissemination of all the selected, same-class spatial marks on the
even slices of the actual periodic temporal-gauge cylinder. -/
theorem tempGaugeExpect_even_classAllBad_le {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))]
    {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε) (o : Fin 3) (c : Fin 2)
    (Q : Finset (SpatialClassIdx m)) :
    tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n),
      (classAllBad o c Q ε).indicator (fun _ => (1 : ℝ))
        (tempSlice U (parityEmbed n 0 j))) ≤
      ((C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)) ^ Q.card) ^ (2*n) := by
  obtain ⟨Ω, hcard, hEq⟩ := even_classAllBad_eq_classProduct (β := β) (n := n) ε o c Q
  rw [hEq]
  have h := tempGaugeExpect_class_subset_le (m := m) (n := n) o c 0 hβ hε Ω
  rw [hcard, mul_comm (2*n) Q.card, pow_mul] at h
  exact h

omit [NeZero (2*m)] in
private theorem tempGaugeExpect_le_of_indicator_bounds {n : ℕ} [NeZero (2*(2*n))]
    {F G : TempCfg L n → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF₀ : ∀ U, 0 ≤ F U) (hG₁ : ∀ U, G U ≤ 1) (hFG : ∀ U, F U ≤ G U) :
    tempGaugeExpect L β n F ≤ tempGaugeExpect L β n G := by
  let W := tempGaugeWeight L β n
  have hInt (H : TempCfg L n → ℝ) (hm : Measurable H)
      (h₀ : ∀ U, 0 ≤ H U) (h₁ : ∀ U, H U ≤ 1) :
      Integrable (fun U => H U * W U) (tempHaar L n) := by
    refine Integrable.of_bound (hm.mul (measurable_tempGaugeWeight β)).aestronglyMeasurable
      (kernelCMax S |β| ^ (2*(2*n))) (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h₀ U) (tempGaugeWeight_pos β U).le)]
    exact (mul_le_mul_of_nonneg_right (h₁ U) (tempGaugeWeight_pos β U).le).trans
      (by simpa [W] using tempGaugeWeight_le β U)
  unfold tempGaugeExpect
  exact div_le_div_of_nonneg_right
    (integral_mono (hInt F hF hF₀ (fun U => (hFG U).trans (hG₁ U)))
      (hInt G hG (fun U => (hF₀ U).trans (hFG U)) hG₁)
      (fun U => mul_le_mul_of_nonneg_right (hFG U) (tempGaugeWeight_pos β U).le))
    (tempGaugeZ_pos β).le

/-- The one-mark decay factor inherited from the four-dimensional
chessboard and the stationary pair comparison. -/
def stationaryClassRate (β ε : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)))

private theorem sqrt_nat_power {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x^k) = (Real.sqrt x)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih, pow_succ]

/-- The corresponding pair event imposes every marked defect at both endpoints. -/
private theorem tempGaugeExpect_even_classAllBad_pair_le_single {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))]
    {ε : ℝ} (o : Fin 3) (c : Fin 2)
    (Q : Finset (SpatialClassIdx m)) :
    let A := classAllBad o c Q ε
    let B := A ×ˢ A
    tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n), B.indicator (fun _ => (1 : ℝ))
      (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n),
        A.indicator (fun _ => (1 : ℝ)) (tempSlice U (parityEmbed n 0 j))) := by
  intro A B
  have hA : MeasurableSet A := measurableSet_classAllBad o c Q ε
  have hB : MeasurableSet B := hA.prod hA
  let F (U : TempCfg L n) := ∏ j : ZMod (2*n), B.indicator (fun _ => (1 : ℝ))
      (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))
  let G (U : TempCfg L n) := ∏ j : ZMod (2*n), A.indicator (fun _ => (1 : ℝ))
      (tempSlice U (parityEmbed n 0 j))
  have hmF : Measurable F := Finset.measurable_prod _ fun j _ =>
    (measurable_const.indicator hB).comp ((measurable_tempSlice _).prodMk (measurable_tempSlice _))
  have hmG : Measurable G := Finset.measurable_prod _ fun _ _ =>
    (measurable_const.indicator hA).comp (measurable_tempSlice _)
  refine tempGaugeExpect_le_of_indicator_bounds hmF hmG ?_ ?_ ?_
  · intro U
    exact Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · intro U
    apply Finset.prod_le_one
    · exact fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro j _
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
  · intro U
    apply Finset.prod_le_prod
    · exact fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · intro j _
      by_cases h : (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1)) ∈ B
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h.1]
      · rw [Set.indicator_of_notMem h]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

/-- The corresponding pair event imposes every marked defect at both endpoints. -/
theorem tempGaugeExpect_even_classAllBad_pair_le {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))]
    {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε) (o : Fin 3) (c : Fin 2)
    (Q : Finset (SpatialClassIdx m)) :
    let A := classAllBad o c Q ε
    let B := A ×ˢ A
    let b := C_chess ^ 12 * β ^ (18 : ℝ) * Real.exp (-β * ε)
    tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n), B.indicator (fun _ => (1 : ℝ))
      (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
      (b ^ Q.card) ^ (2*n) :=
  (tempGaugeExpect_even_classAllBad_pair_le_single (β := β) (n := n) o c Q).trans
    (tempGaugeExpect_even_classAllBad_le hβ hε o c Q)

/-- A tail of even-period defect bounds controls the stationary slice.
This permits a finite-period correction that disappears as the cylinder
length grows. -/
theorem groundStateMeasure_classAllBad_le_of_even_pair_tail
    (E : PrincipalEigenpair S β) (hβ₀ : 0 ≤ β) {ε b : ℝ} (hb : 0 ≤ b)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (N : ℕ)
    (hPeriod : ∀ (n : ℕ) [NeZero (2*n)] [NeZero (2*(2*n))], N ≤ n →
      let A := classAllBad o c Q ε
      let B := A ×ˢ A
      tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n), B.indicator (fun _ => (1 : ℝ))
        (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        (b ^ Q.card) ^ (2*n)) :
    (groundStateMeasure E).real (classAllBad o c Q ε) ≤ (Real.sqrt (Real.sqrt b))^Q.card := by
  let A := classAllBad o c Q ε
  let B : Set (Cfg × Cfg) := A ×ˢ A
  have hA : MeasurableSet A := measurableSet_classAllBad o c Q ε
  have hB : MeasurableSet B := hA.prod hA
  have hswap (U V : Cfg) : (V,U) ∈ B ↔ (U,V) ∈ B := by
    change (V ∈ A ∧ U ∈ A) ↔ (U ∈ A ∧ V ∈ A)
    exact and_comm
  have hPath := twoSlice_event_probability_le_of_tail E (pow_nonneg hb Q.card) B hB hswap N hPeriod
  have hPair : (twoSliceLaw E).real B ≤ Real.sqrt (b ^ Q.card) := by
    rw [← map_slabPathMeasure_one_eq_twoSliceLaw E, Measure.real_def,
      Measure.map_apply ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) hB]
    exact hPath
  have hLaw : twoSliceLaw E = stationaryPairLaw E 1 := by
    simp [twoSliceLaw, stationaryPairLaw, doobKernelPow]
  rw [hLaw, stationaryPairLaw_real_prod E 1 hA hA] at hPair
  have h := (sq_real_measure_le_rectangleFlow_of_nonneg E hβ₀ 1 hA).trans hPair
  have hroot := Real.le_sqrt_of_sq_le h
  rw [sqrt_nat_power hb, sqrt_nat_power (Real.sqrt_nonneg b)] at hroot
  exact hroot

/-- On the actual stationary Wilson slice, the probability that all
selected same-class spatial plaquettes are bad decays with their number. -/
theorem groundStateMeasure_classAllBad_le
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) :
    (groundStateMeasure E).real (classAllBad o c Q ε) ≤ (stationaryClassRate β ε)^Q.card := by
  exact groundStateMeasure_classAllBad_le_of_even_pair_tail E (by linarith only [hβ])
    (by positivity) o c Q 0 (fun n _ _ _ => tempGaugeExpect_even_classAllBad_pair_le hβ hε o c Q)

/-- A normalized coupling-shift envelope controls the finite even-period
pair restriction, before taking a stationary transfer limit. -/
theorem tempGaugeExpect_even_classAllBad_pair_le_couplingShift
    {n : ℕ} [NeZero (2*n)] [NeZero (2*(2*n))] {ε s C : ℝ} (hs : 0 ≤ s)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m))
    (hRatio :
      (Real.exp (s * (6*((L^3*(4*n) : ℕ) : ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n) ^
        (1 / ((L^3*n : ℕ) : ℝ)) ≤ C) :
    let A := classAllBad o c Q ε
    let B := A ×ˢ A
    tempGaugeExpect L β n (fun U => ∏ j : ZMod (2*n), B.indicator (fun _ => (1 : ℝ))
      (tempSlice U (parityEmbed n 0 j), tempSlice U (parityEmbed n 0 j + 1))) ≤
        ((C * Real.exp (-s*ε))^Q.card)^(2*n) := by
  obtain ⟨Ω, hcard, hEq⟩ := even_classAllBad_eq_classProduct (β := β) (n := n) ε o c Q
  have h1 := tempGaugeExpect_even_classAllBad_pair_le_single (β := β) (n := n) (ε := ε) o c Q
  dsimp only at h1
  rw [hEq] at h1
  have h2 := tempGaugeExpect_class_subset_le_couplingShift o c 0 β ε s hs Ω
  let R := Real.exp (s * (6*((L^3*(4*n) : ℕ) : ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n
  let V := ((L^3*n : ℕ) : ℝ)
  have hR : 0 ≤ R :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (tempGaugeZ_pos _).le) (tempGaugeZ_pos _).le
  refine (h1.trans h2).trans ?_
  change R ^ ((Ω.card:ℝ) / V) * Real.exp (-s*ε*Ω.card) ≤ _
  rw [show (Ω.card:ℝ) / V = (1/V)*Ω.card by ring,
    Real.rpow_mul hR, Real.rpow_natCast,
    show -s*ε*(Ω.card:ℝ) = (Ω.card:ℝ)*(-s*ε) by ring, Real.exp_nat_mul, ← mul_pow]
  rw [hcard, mul_comm (2*n) Q.card, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (mul_nonneg (Real.rpow_nonneg hR _) (Real.exp_pos _).le) _)
    (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hR _) (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right hRatio (Real.exp_pos _).le) _) _

/-- A uniform shifted partition envelope on sufficiently long periods gives
a stationary defect tail. The normalization uses the identity-seam
transfer trace in the comparison and the ground-state slice in the
conclusion. -/
theorem groundStateMeasure_classAllBad_le_of_tail_couplingShift
    (E : PrincipalEigenpair S β) (hβ : 0 ≤ β) {ε s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (N₀ : ℕ)
    (hRatio : ∀ (n : ℕ) [NeZero (2*n)] [NeZero (2*(2*n))], N₀ ≤ n →
      (Real.exp (s * (6*((L^3*(4*n) : ℕ) : ℝ))) * tempGaugeZ L (β-s) n / tempGaugeZ L β n) ^
        (1 / ((L^3*n : ℕ) : ℝ)) ≤ C) :
    (groundStateMeasure E).real (classAllBad o c Q ε) ≤
      (Real.sqrt (Real.sqrt (C * Real.exp (-s*ε))))^Q.card := by
  refine groundStateMeasure_classAllBad_le_of_even_pair_tail E hβ
    (mul_nonneg hC (Real.exp_pos _).le) o c Q N₀ ?_
  intro n _ _ hn
  exact tempGaugeExpect_even_classAllBad_pair_le_couplingShift hs o c Q (hRatio n hn)

#print axioms groundStateMeasure_classAllBad_le_of_tail_couplingShift

open Classical in
/-- A specified number of tagged plaquettes in the class exceed the threshold. -/
def classBadCountSet (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m))
    (ε : ℝ) (k : ℕ) : Set Cfg :=
  {U | k ≤ (Q.filter (fun x => U ∈ badSliceSet {spatialClassPlaq o c x} ε)).card}

theorem classBadCountSet_eq_biUnion (o : Fin 3) (c : Fin 2)
    (Q : Finset (SpatialClassIdx m)) (ε : ℝ) (k : ℕ) :
    classBadCountSet o c Q ε k = ⋃ q ∈ Q.powersetCard k, classAllBad o c q ε := by
  classical
  let T (U : Cfg) := Q.filter (fun x => U ∈ badSliceSet {spatialClassPlaq o c x} ε)
  ext U
  constructor
  · intro hU
    obtain ⟨q, hqt, hk⟩ := Finset.exists_subset_card_eq (show k ≤ (T U).card from hU)
    have hqQ : q ⊆ Q := hqt.trans (Finset.filter_subset _ _)
    apply Set.mem_iUnion.mpr
    refine ⟨q, Set.mem_iUnion.mpr ⟨Finset.mem_powersetCard.mpr ⟨hqQ, hk⟩, ?_⟩⟩
    exact fun x hx => (Finset.mem_filter.mp (hqt hx)).2
  · intro hU
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hU
    obtain ⟨hq, hqU⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hqQ, hqk⟩ := Finset.mem_powersetCard.mp hq
    have hqt : q ⊆ T U := fun x hx => Finset.mem_filter.mpr ⟨hqQ hx, hqU x hx⟩
    change k ≤ (T U).card
    rw [← hqk]
    exact Finset.card_le_card hqt

theorem measurableSet_classBadCountSet (o : Fin 3) (c : Fin 2)
    (Q : Finset (SpatialClassIdx m)) (ε : ℝ) (k : ℕ) :
    MeasurableSet (classBadCountSet o c Q ε k) := by
  rw [classBadCountSet_eq_biUnion]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => measurableSet_classAllBad o c q ε

open Classical in
/-- Binomial upper bound on the count tail among the selected spatial tags. -/
theorem groundStateMeasure_classBadCount_ge_le
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (k : ℕ) :
    (groundStateMeasure E).real (classBadCountSet o c Q ε k) ≤
      (Q.card.choose k : ℝ) * (stationaryClassRate β ε)^k := by
  classical
  let π := groundStateMeasure E
  rw [classBadCountSet_eq_biUnion]
  calc
    _ ≤ ∑ q ∈ Q.powersetCard k, π.real (classAllBad o c q ε) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Q.powersetCard k, (stationaryClassRate β ε)^k := by
      refine Finset.sum_le_sum fun q hq => ?_
      simpa only [(Finset.mem_powersetCard.mp hq).2] using
        groundStateMeasure_classAllBad_le E hβ hε o c q
    _ = _ := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

/-- The fourth-root chessboard rate at a logarithmic Wilson defect cutoff. -/
theorem stationaryClassRate_log {β : ℝ} (hβ : 0 < β) :
    stationaryClassRate β (22 * Real.log β / β) = C_chess^3 / β := by
  have hexp : Real.exp (-β * (22 * Real.log β / β)) = β ^ (-22 : ℝ) := by
    rw [Real.rpow_def_of_pos hβ]
    congr 1
    field_simp [hβ.ne']
  have hEq : C_chess ^ 12 * β ^ (18 : ℝ) *
      Real.exp (-β * (22 * Real.log β / β)) = ((C_chess^3 / β)^2)^2 := by
    rw [hexp, mul_assoc, ← Real.rpow_add hβ, show (18 : ℝ) + (-22) = -4 by norm_num,
      Real.rpow_neg hβ.le]
    simp only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    ring
  unfold stationaryClassRate
  rw [hEq, Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (div_nonneg (pow_nonneg C_chess_pos.le _) hβ.le)]

open Classical in
/-- When the rate pays for the choice of tags, the stationary probability
of a fixed positive fraction of bad tags decays geometrically. -/
theorem groundStateMeasure_classBadCount_ge_le_geometric
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (o : Fin 3) (c : Fin 2) (Q : Finset (SpatialClassIdx m)) (k d : ℕ)
    (hsize : Q.card ≤ d*k) (hrate : (2:ℝ)^d * stationaryClassRate β ε ≤ 1/2) :
    (groundStateMeasure E).real (classBadCountSet o c Q ε k) ≤
      (1/2 : ℝ)^k := by
  have hρ : 0 ≤ stationaryClassRate β ε := Real.sqrt_nonneg _
  have hchoose : (Q.card.choose k : ℝ) ≤ (2:ℝ)^Q.card := by
    exact_mod_cast Nat.choose_le_two_pow Q.card k
  calc
    _ ≤ (Q.card.choose k : ℝ) * (stationaryClassRate β ε)^k :=
      groundStateMeasure_classBadCount_ge_le E hβ hε o c Q k
    _ ≤ (2:ℝ)^(d*k) * (stationaryClassRate β ε)^k :=
      mul_le_mul_of_nonneg_right
        (hchoose.trans (pow_le_pow_right₀ (by norm_num) hsize)) (pow_nonneg hρ _)
    _ = ((2:ℝ)^d * stationaryClassRate β ε)^k := by rw [pow_mul, mul_pow]
    _ ≤ (1/2 : ℝ)^k := pow_le_pow_left₀ (mul_nonneg (by positivity) hρ) hrate k

/-- The good event obtained by testing the defect count separately in the
six spatial orientation and parity classes. -/
def spatialClassGoodSet (ε : ℝ) (k : ℕ) : Set Cfg :=
  (⋃ c : Fin 3 × Fin 2, classBadCountSet c.1 c.2 Finset.univ ε k)ᶜ

set_option maxHeartbeats 600000 in
theorem measurableSet_spatialClassGoodSet (ε : ℝ) (k : ℕ) :
    MeasurableSet (spatialClassGoodSet (m := m) ε k) := by
  unfold spatialClassGoodSet
  apply MeasurableSet.compl
  exact MeasurableSet.iUnion fun c : Fin 3 × Fin 2 =>
    measurableSet_classBadCountSet (m := m) c.1 c.2 Finset.univ ε k

theorem spatialClassIdx_card : Fintype.card (SpatialClassIdx m) = L^2 * (2*m) := by
  simp [SpatialClassIdx, Fintype.card_prod, ZMod.card, pow_two, Nat.mul_assoc]

/-- The all-class exterior loses only a factor of six in the geometric
stationary defect-count bound. -/
theorem groundStateMeasure_spatialClassGood_compl_le
    (E : PrincipalEigenpair S β) {ε : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (k d : ℕ) (hsize : L^2 * (2*m) ≤ d*k)
    (hrate : (2:ℝ)^d * stationaryClassRate β ε ≤ 1/2) :
    (groundStateMeasure E).real (spatialClassGoodSet (m := m) ε k)ᶜ ≤ 6 * (1/2:ℝ)^k := by
  let π := groundStateMeasure E
  rw [spatialClassGoodSet, compl_compl]
  calc
    _ ≤ ∑ c : Fin 3 × Fin 2, π.real (classBadCountSet c.1 c.2 Finset.univ ε k) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _c : Fin 3 × Fin 2, (1/2:ℝ)^k := by
      apply Finset.sum_le_sum
      intro c _
      refine groundStateMeasure_classBadCount_ge_le_geometric E hβ hε c.1 c.2 _ k d ?_ hrate
      rwa [Finset.card_univ, spatialClassIdx_card]
    _ = _ := by simp [Fintype.card_prod, nsmul_eq_mul]

#print axioms groundStateMeasure_spatialClassGood_compl_le
#print axioms stationaryClassRate_log
#print axioms groundStateMeasure_classBadCount_ge_le_geometric
#print axioms groundStateMeasure_classAllBad_le
#print axioms groundStateMeasure_classBadCount_ge_le
#print axioms tempGaugeExpect_even_classAllBad_le

end
end MathIR.YM.SU2WilsonStationaryClassDensity
