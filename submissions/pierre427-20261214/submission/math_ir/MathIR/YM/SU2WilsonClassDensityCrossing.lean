import MathIR.YM.SU2WilsonStationaryClassDensity
import MathIR.YM.SU2WilsonWindingThresholdCoarea
import MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Separated native Wilson crossings on the spatial class good event

The all-class count estimate supplies the exterior-mass term in the
native separated crossing inequality. At logarithmic defect cutoff it
can be smaller than the polynomial winding floor on large tori.
-/

set_option autoImplicit false

open Filter MeasureTheory Set Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU2ToronCapTwoTime (rectangleFlow stationaryPairLaw_real_prod)
open MathIR.YM.SU2UnitaryTraceChessboardEscape
open MathIR.YM.SU2WilsonLowEnergyExteriorChessboard
open MathIR.YM.SU2WilsonProjectedPivotVariance (projectedPivotRadius)
open MathIR.YM.SU2WilsonProjectedWindingStrip (projectedStapleConstant)
open MathIR.YM.SU2WilsonStationaryClassDensity
open MathIR.YM.SU2WilsonWindingOrbitChord (meanWinding continuous_meanWinding)
open MathIR.YM.SU2WilsonWindingThresholdCoarea

namespace MathIR.YM.SU2WilsonClassDensityCrossing

noncomputable section

variable {m : ℕ} [NeZero (2*m)] [NeZero (2*(2*m))] {β : ℝ}
local notation "L" => (2 * (2 * m))
local notation "S" => spatialTorus3D L
local notation "Cfg" => SpatialConfig S

/-- The projected-block crossing survives restriction to the class-count
good event, with one geometrically small exterior charge. -/
theorem exists_separatedCrossing_spatialClassGood_physical
    (E : PrincipalEigenpair S β) {ε a τ : ℝ} (hβ : 1/30 ≤ β) (hε : 0 < ε)
    (ha : 0 < a) (hτ : 0 < τ) (k d : ℕ) (hsize : L^2 * (2*m) ≤ d*k)
    (hrate : (2:ℝ)^d * stationaryClassRate β ε ≤ 1/2) (axis : Fin 3) :
    let b := projectedPivotRadius β ^ 2 / (4 * ((L : ℕ) : ℝ)^2)
    let r := Real.sqrt b / 2
    let G := spatialClassGoodSet (m := m) ε k
    let hG := measurableSet_spatialClassGoodSet (m := m) ε k
    ∃ t ∈ Icc (-1:ℝ) 1, b/16 - 6*(1/2:ℝ)^k ≤
      rectangleFlow E (2*Nat.ceil (τ/(2*a))) ({U | meanWinding axis U + r ≤ t} ∩ G)
        ({V | t < meanWinding axis V - r} ∩ G)
        ((measurableSet_lt measurable_const
          ((continuous_meanWinding axis).measurable.sub_const r)).inter hG) := by
  intro b r G hG
  have hn : 0 < 2*m := NeZero.pos _
  have hL : 2 ≤ L := by omega
  have hβ₀ : 0 ≤ β := by linarith only [hβ]
  obtain ⟨t, ht, hflow⟩ := exists_windingSeparatedFlow_ge_projectedBlock_physical E hβ₀ hL axis ha hτ
  let A : Set Cfg := {U | meanWinding axis U + r ≤ t}
  let B : Set Cfg := {V | t < meanWinding axis V - r}
  have hw : Measurable (meanWinding axis : Cfg → ℝ) := (continuous_meanWinding axis).measurable
  have hA : MeasurableSet A := measurableSet_le (hw.add_const r) measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const (hw.sub_const r)
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr fun U h₁ h₂ => ?_
    have hr : 0 ≤ r := by dsimp [r]; positivity
    change meanWinding axis U + r ≤ t at h₁
    change t < meanWinding axis U - r at h₂
    linarith only [h₁, h₂, hr]
  have hBad : (groundStateMeasure E).real Gᶜ ≤ 6*(1/2:ℝ)^k :=
    groundStateMeasure_spatialClassGood_compl_le E hβ hε k d hsize hrate
  have hGood := rectangleFlow_inter_good_ge E (2*Nat.ceil (τ/(2*a))) hA hB hG hAB
  change b/16 ≤ rectangleFlow E (2*Nat.ceil (τ/(2*a))) A B hB at hflow
  refine ⟨t, ht, ?_⟩
  exact (sub_le_sub_left hBad _).trans ((sub_le_sub_right hflow _).trans hGood)

/-- The logarithmic cutoff and half-class count give an explicit
geometric exterior charge with no unspecified good-event probability. -/
theorem exists_separatedCrossing_spatialClassGood_log
    (E : PrincipalEigenpair S β) (hβ : 1 < β) (hstrong : 8*C_chess^3 ≤ β)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (axis : Fin 3) :
    let ε := 22 * Real.log β / β
    let k := m*L^2
    let b := projectedPivotRadius β ^ 2 / (4 * ((L : ℕ) : ℝ)^2)
    let r := Real.sqrt b / 2
    let G := spatialClassGoodSet (m := m) ε k
    let hG := measurableSet_spatialClassGoodSet (m := m) ε k
    ∃ t ∈ Icc (-1:ℝ) 1, b/16 - 6*(1/2:ℝ)^k ≤
      rectangleFlow E (2*Nat.ceil (τ/(2*a))) ({U | meanWinding axis U + r ≤ t} ∩ G)
        ({V | t < meanWinding axis V - r} ∩ G)
        ((measurableSet_lt measurable_const
          ((continuous_meanWinding axis).measurable.sub_const r)).inter hG) := by
  intro ε k b r G hG
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hε : 0 < ε := div_pos (mul_pos (by norm_num) (Real.log_pos hβ)) hβ₀
  have hrate : (2:ℝ)^2 * stationaryClassRate β ε ≤ 1/2 := by
    rw [stationaryClassRate_log hβ₀, ← mul_div_assoc, div_le_iff₀ hβ₀]
    nlinarith only [hstrong]
  have hsize : L^2 * (2*m) ≤ 2*k := by
    dsimp [k]
    rw [show L^2 * (2*m) = 2*(m*L^2) by ring]
  exact exists_separatedCrossing_spatialClassGood_physical E (by linarith only [hβ])
    hε ha hτ k 2 hsize hrate axis

/-- A geometric error with fixed prefactor eventually lies below the winding
crossing floor, uniformly for couplings at most the spatial side. -/
theorem eventually_geometric_le_half_crossing (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, 0 ≤ β → β ≤ ((2*(2*m) : ℕ) : ℝ) →
      c*(1/2:ℝ)^m ≤
        projectedPivotRadius β ^ 2 / (128 * ((2*(2*m) : ℕ) : ℝ)^2) := by
  let K := 20480000 * projectedStapleConstant^2
  have hC : 0 < projectedStapleConstant := by unfold projectedStapleConstant; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hlim : Tendsto (fun m : ℕ => c * K * ((m : ℝ)^4 * (1/2:ℝ)^m))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := c*K)).mul
      (tendsto_pow_const_mul_const_pow_of_lt_one 4 (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1))
  have hev : ∀ᶠ m : ℕ in atTop, c * K * ((m : ℝ)^4 * (1/2:ℝ)^m) < 1 :=
    (tendsto_order.mp hlim).2 1 zero_lt_one
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with m hm hm₁ β hβ hLβ
  let x := (m : ℝ)
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast hm₁
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hside : ((2*(2*m) : ℕ) : ℝ) = 4*x := by push_cast; dsimp [x]; ring
  have hDen : 0 < (4 * projectedStapleConstant * (1+6*β))^2 * (128*(4*x)^2) := by positivity
  have hlin : 1+6*β ≤ 25*x := by rw [hside] at hLβ; linarith only [hLβ, hx]
  have hUp : (4 * projectedStapleConstant * (1+6*β))^2 * (128*(4*x)^2) ≤ K*x^4 := by
    have hlin' := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 4*projectedStapleConstant)
    calc
      _ ≤ (4*projectedStapleConstant*(25*x))^2*(128*(4*x)^2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlin' 2) (by positivity)
      _ = _ := by dsimp [K]; ring
  calc
    _ ≤ 1/(K*x^4) := by
      apply (le_div_iff₀ (by positivity : 0 < K*x^4)).mpr
      change c * K * (x^4 * (1/2:ℝ)^m) < 1 at hm
      convert hm.le using 1
      ring
    _ ≤ 1/((4*projectedStapleConstant*(1+6*β))^2*(128*(4*x)^2)) :=
      one_div_le_one_div_of_le hDen hUp
    _ = _ := by
      rw [hside, projectedPivotRadius, inv_pow]
      simp only [div_eq_mul_inv, one_mul, mul_inv_rev, mul_comm]

/-- The six-class exterior charge is eventually smaller than half the
polynomial crossing floor for couplings at most the spatial side. -/
theorem eventually_class_exterior_le_half_crossing :
    ∀ᶠ m : ℕ in atTop, ∀ β : ℝ, 0 ≤ β → β ≤ ((2*(2*m) : ℕ) : ℝ) →
      6*(1/2:ℝ)^(m*(2*(2*m))^2) ≤
        projectedPivotRadius β ^ 2 / (128 * ((2*(2*m) : ℕ) : ℝ)^2) := by
  filter_upwards [eventually_geometric_le_half_crossing 6, eventually_ge_atTop (1 : ℕ)]
    with m hfloor hm β hβ hside
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (hfloor β hβ hside)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.le_mul_of_pos_right m (pow_pos (by omega : 0 < 2*(2*m)) _))

/-- In the explicit large-torus regime the good event retains at least
half of the separated crossing floor. -/
theorem exists_separatedCrossing_spatialClassGood_log_half_floor
    (E : PrincipalEigenpair S β) (hβ : 1 < β) (hstrong : 8*C_chess^3 ≤ β)
    {a τ : ℝ} (ha : 0 < a) (hτ : 0 < τ) (axis : Fin 3)
    (hexterior : 6*(1/2:ℝ)^(m*L^2) ≤ projectedPivotRadius β ^ 2 / (128*((L : ℕ) : ℝ)^2)) :
    let ε := 22 * Real.log β / β
    let G := spatialClassGoodSet (m := m) ε (m*L^2)
    let hG := measurableSet_spatialClassGoodSet (m := m) ε (m*L^2)
    let r := Real.sqrt (projectedPivotRadius β ^ 2 / (4 * ((L : ℕ) : ℝ)^2)) / 2
    ∃ t ∈ Icc (-1:ℝ) 1, projectedPivotRadius β ^ 2 / (128*((L : ℕ) : ℝ)^2) ≤
      rectangleFlow E (2*Nat.ceil (τ/(2*a))) ({U | meanWinding axis U + r ≤ t} ∩ G)
        ({V | t < meanWinding axis V - r} ∩ G)
        ((measurableSet_lt measurable_const
          ((continuous_meanWinding axis).measurable.sub_const r)).inter hG) := by
  obtain ⟨t, ht, hf⟩ := exists_separatedCrossing_spatialClassGood_log E hβ hstrong ha hτ axis
  refine ⟨t, ht, le_trans ?_ hf⟩
  rw [show projectedPivotRadius β ^ 2 / (4 * ((L : ℕ) : ℝ)^2) / 16 =
      2 * (projectedPivotRadius β ^ 2 / (128*((L : ℕ) : ℝ)^2)) by ring]
  linarith only [hexterior]

/-- At large side, bounded-above coupling and logarithmic defect cap,
the bad-density error consumes at most half the projected flow bound. -/
theorem exists_large_side_classGood_crossing :
    ∃ M : ℕ, ∀ (j : ℕ) [NeZero (2*j)] [NeZero (2*(2*j))], M ≤ j →
      ∀ (z : ℝ) (E : PrincipalEigenpair (spatialTorus3D (2*(2*j))) z),
      1 < z → 8*C_chess^3 ≤ z → z ≤ ((2*(2*j) : ℕ) : ℝ) →
      ∀ (a τ : ℝ), 0 < a → 0 < τ → ∀ axis : Fin 3,
        let l := ((2*(2*j) : ℕ) : ℝ)
        let ε := 22 * Real.log z / z
        let G := spatialClassGoodSet (m := j) ε (j*(2*(2*j))^2)
        let hG := measurableSet_spatialClassGoodSet (m := j) ε (j*(2*(2*j))^2)
        let r := Real.sqrt (projectedPivotRadius z ^ 2 / (4*l^2)) / 2
        ∃ t ∈ Icc (-1:ℝ) 1, projectedPivotRadius z ^ 2 / (128*l^2) ≤
          rectangleFlow E (2*Nat.ceil (τ/(2*a))) ({U | meanWinding axis U + r ≤ t} ∩ G)
            ({V | t < meanWinding axis V - r} ∩ G)
            ((measurableSet_lt measurable_const
              ((continuous_meanWinding axis).measurable.sub_const r)).inter hG) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp eventually_class_exterior_le_half_crossing
  refine ⟨M, ?_⟩
  intro j _ _ hj z E hz hstrong hzUpper a τ ha hτ axis
  exact exists_separatedCrossing_spatialClassGood_log_half_floor E hz hstrong ha hτ axis
    (hM j hj z (zero_lt_one.trans hz).le hzUpper)

/-- The six spatial chessboard classes enumerate every plaquette exactly
once, with the same class indexing used by the trace estimate. -/
def spatialClassPlaqEquiv :
    ((Fin 3 × Fin 2) × SpatialClassIdx m) ≃ (spatialTorus3D L).Plaq := by
  let f (x : (Fin 3 × Fin 2) × SpatialClassIdx m) :=
    spatialClassPlaq x.1.1 x.1.2 x.2
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩)
  · intro p
    let t : ZMod (2*(2*(1:ℕ))) := 0
    let c := plaqToClass (m := m) (n := 1) t p
    let i := plaqToIdx (m := m) (n := 1) t p
    let x : SpatialClassIdx m := (i.1, i.2.1, i.2.2.1)
    refine ⟨((c.1,c.2.1),x), ?_⟩
    have hp := congrArg Prod.snd (classPlaq_plaqToClass_plaqToIdx (m := m) (n := 1) t p)
    have hx (o : Fin 3) : spatialClassPlaq o c.2.1 x = (classPlaq m 1 o c.2.1 c.2.2 i).2 := by
      fin_cases o <;> rfl
    exact (hx c.1).trans hp
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      spatialClassIdx_card, spatialTorus3D_plaq_card]
    ring

/-- Below half the class count in every class implies below half the
global defect density in the existing Wilson good-density event. -/
theorem spatialClassGoodSet_subset_originalGood {ε : ℝ} :
    spatialClassGoodSet (m := m) ε (m*L^2) ⊆
      (badPlaquetteDensitySet (Finset.univ : Finset (spatialTorus3D L).Plaq) ε (1/2))ᶜ := by
  classical
  intro U hU
  let T (c : Fin 3 × Fin 2) := (Finset.univ : Finset (SpatialClassIdx m)).filter
    (fun x => U ∈ badSliceSet {spatialClassPlaq c.1 c.2 x} ε)
  have hl (c : Fin 3 × Fin 2) : (T c).card < m*L^2 := by
    apply lt_of_not_ge
    intro hc
    exact hU (Set.mem_iUnion.mpr ⟨c, hc⟩)
  let b (p : (spatialTorus3D L).Plaq) : ℝ :=
    (badSliceSet {p} ε).indicator (fun _ => (1 : ℝ)) U
  have hsum : ∑ p, b p = ∑ c : Fin 3 × Fin 2, ((T c).card : ℝ) := by
    let e := spatialClassPlaqEquiv (m := m)
    rw [← Equiv.sum_comp e b, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro c _
    change (∑ x : SpatialClassIdx m, b (spatialClassPlaq c.1 c.2 x)) = ((T c).card : ℝ)
    simp only [b, Set.indicator_apply, T, Finset.sum_boole]
  have hsumlt : ∑ c : Fin 3 × Fin 2, ((T c).card : ℝ) < 6 * ((m*L^2 : ℕ) : ℝ) := by
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun c : Fin 3 × Fin 2 => fun _ => (by exact_mod_cast hl c :
        ((T c).card : ℝ) < ((m*L^2 : ℕ) : ℝ)))
    simpa [Fintype.card_prod, nsmul_eq_mul] using h
  have hCard : 0 < ((3 * L^3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 3) (pow_pos (NeZero.pos L) 3)
  change ¬ (1/2 : ℝ) ≤ badPlaquetteDensity Finset.univ ε U
  apply not_le_of_gt
  unfold badPlaquetteDensity
  change ((Finset.univ : Finset (spatialTorus3D L).Plaq).card : ℝ)⁻¹ *
      (∑ p, b p) < 1/2
  rw [hsum, Finset.card_univ, spatialTorus3D_plaq_card, mul_comm, ← div_eq_mul_inv,
    div_lt_iff₀ hCard]
  refine hsumlt.trans_le ?_
  push_cast
  ring_nf
  exact le_rfl

/-- The retained crossing also lies in the existing Wilson good-density
event for the full spatial plaquette set. -/
theorem exists_large_side_originalGood_crossing :
    ∃ M : ℕ, ∀ (j : ℕ) [NeZero (2*j)] [NeZero (2*(2*j))], M ≤ j →
      ∀ (z : ℝ) (E : PrincipalEigenpair (spatialTorus3D (2*(2*j))) z),
      1 < z → 8*C_chess^3 ≤ z → z ≤ ((2*(2*j) : ℕ) : ℝ) →
      ∀ (a τ : ℝ), 0 < a → 0 < τ → ∀ axis : Fin 3,
        let l := ((2*(2*j) : ℕ) : ℝ)
        let ε := 22 * Real.log z / z
        let G := (badPlaquetteDensitySet (Finset.univ : Finset (spatialTorus3D (2*(2*j))).Plaq)
          ε (1/2))ᶜ
        let hG := (measurableSet_badPlaquetteDensitySet Finset.univ ε (1/2)).compl
        let r := Real.sqrt (projectedPivotRadius z ^ 2 / (4*l^2)) / 2
        ∃ t ∈ Icc (-1:ℝ) 1, projectedPivotRadius z ^ 2 / (128*l^2) ≤
          rectangleFlow E (2*Nat.ceil (τ/(2*a))) ({U | meanWinding axis U + r ≤ t} ∩ G)
            ({V | t < meanWinding axis V - r} ∩ G)
            ((measurableSet_lt measurable_const
              ((continuous_meanWinding axis).measurable.sub_const r)).inter hG) := by
  obtain ⟨M, hM⟩ := exists_large_side_classGood_crossing
  refine ⟨M, ?_⟩
  intro j _ _ hj z E hz hstrong hzUpper a τ ha hτ axis l ε G hG r
  obtain ⟨t, ht, hf⟩ := hM j hj z E hz hstrong hzUpper a τ ha hτ axis
  let U := spatialClassGoodSet (m := j) ε (j*(2*(2*j))^2)
  have hU : MeasurableSet U := measurableSet_spatialClassGoodSet _ _
  have hUG : U ⊆ G := spatialClassGoodSet_subset_originalGood
  let A : Set (SpatialConfig (spatialTorus3D (2*(2*j)))) := {X | meanWinding axis X + r ≤ t}
  let B : Set (SpatialConfig (spatialTorus3D (2*(2*j)))) := {Y | t < meanWinding axis Y - r}
  have hA : MeasurableSet A :=
    measurableSet_le ((continuous_meanWinding axis).measurable.add_const r) measurable_const
  have hB : MeasurableSet B :=
    measurableSet_lt measurable_const ((continuous_meanWinding axis).measurable.sub_const r)
  refine ⟨t, ht, hf.trans ?_⟩
  rw [← stationaryPairLaw_real_prod E _ (hA.inter hU) (hB.inter hU),
    ← stationaryPairLaw_real_prod E _ (hA.inter hG) (hB.inter hG)]
  exact measureReal_mono (Set.prod_mono (Set.inter_subset_inter_right _ hUG)
    (Set.inter_subset_inter_right _ hUG))

#print axioms exists_large_side_originalGood_crossing
#print axioms spatialClassGoodSet_subset_originalGood
#print axioms exists_large_side_classGood_crossing
#print axioms eventually_class_exterior_le_half_crossing
#print axioms exists_separatedCrossing_spatialClassGood_log_half_floor
#print axioms exists_separatedCrossing_spatialClassGood_physical
#print axioms exists_separatedCrossing_spatialClassGood_log

end
end MathIR.YM.SU2WilsonClassDensityCrossing
