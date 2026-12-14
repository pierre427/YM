import MathIR.YM.SU2PeriodicIntegerBoxComparison
import MathIR.YM.SU2DiamondWilsonEnergyDensityTail

/-! # Conditional interior energy tails with an explicit crossing-plaquette cost -/

open MeasureTheory
open scoped Classical ENNReal
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence (nativeEdge diamondEdge)
open MathIR.YM.SU2DiamondPeriodicBoxSpecification
open MathIR.YM.SU2DiamondPeriodicBoxResampling
open MathIR.YM.SU2PeriodicIntegerBoxGeometry
open MathIR.YM.SU2PeriodicIntegerBoxComparison (fullWeight_factor_box)
open MathIR.YM.SU2DiamondWilsonEnergyDensityTail (linkNeighborhood linkNeighborhood_mass_pos)
open MathIR.YM.CanonicalStrongCouplingMixing (boxPlaqs cubeBox)
open MathIR.YM.SU2Wilson4DUVStabilityAndSchwingerDyson (plaquette_defect_four_link_le)

namespace MathIR.YM.SU2DiamondPeriodicLocalEnergyTail

variable {N n : ℕ} [NeZero N]

/-- All native plaquettes touching the active integer box. -/
noncomputable def incidentPlaqs (N n : ℕ) : Finset (TorusPlaq N) :=
  (boxPlaqs (cubeBox n)).image (reducePlaq N n)

/-- The incident plaquettes whose four links are active. -/
noncomputable def interiorPlaqs (N n : ℕ) : Finset (TorusPlaq N) :=
  (incidentPlaqs N n).filter
    (fun p => ∀ k, ∃ a : ActiveLink (2*n+2), nativeActive N a = nativeEdge p k)

/-- The plaquettes crossing the interface between active and exterior links. -/
noncomputable def crossingPlaqs (N n : ℕ) : Finset (TorusPlaq N) :=
  incidentPlaqs N n \ interiorPlaqs N n

private noncomputable def assemble (U : TorusLink N → SU2)
    (u : ActiveLink (2*n+2) → SU2) : TorusLink N → SU2 :=
  Function.extend (nativeActive N) u U

private noncomputable def halfTrace (U : TorusLink N → SU2) (p : TorusPlaq N) : ℝ :=
  SU2.halfTr (torusPlaqHolonomy U p)

omit [NeZero N] in
private theorem halfTrace_congr {U V : TorusLink N → SU2} (p : TorusPlaq N)
    (h : ∀ k, U (nativeEdge p k) = V (nativeEdge p k)) : halfTrace U p = halfTrace V p := by
  change SU2.halfTr (U (nativeEdge p 0) * U (nativeEdge p 1) *
    (U (nativeEdge p 2))⁻¹ * (U (nativeEdge p 3))⁻¹) =
    SU2.halfTr (V (nativeEdge p 0) * V (nativeEdge p 1) *
    (V (nativeEdge p 2))⁻¹ * (V (nativeEdge p 3))⁻¹)
  rw [h 0, h 1, h 2, h 3]

/-- The interior plaquette defect sum, an observable of active links only. -/
noncomputable def interiorDefect (N n : ℕ) (u : ActiveLink (2*n+2) → SU2) : ℝ :=
  ∑ p ∈ interiorPlaqs N n, (1 - halfTrace (assemble (fun _ => 1) u) p)

private theorem interior_defect_eq_of_fill (h : 2*n+2 < N)
    (U : TorusLink N → SU2) (u : ActiveLink (2*n+2) → SU2) :
    (∑ p ∈ interiorPlaqs N n, (1 - halfTrace (assemble U u) p)) = interiorDefect N n u := by
  unfold interiorDefect
  apply Finset.sum_congr rfl
  intro p hp
  congr 1
  apply halfTrace_congr
  intro k
  obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hp).2 k
  rw [← ha]
  exact ((nativeActive_injective h).extend_apply u U a).trans
    ((nativeActive_injective h).extend_apply u (fun _ => 1) a).symm

private theorem interior_defect_le_of_near (h : 2*n+2 < N)
    {δ : ℝ} (hδ : 0 < δ) (u : ActiveLink (2*n+2) → SU2)
    (hu : ∀ a, u a ∈ linkNeighborhood δ) :
    interiorDefect N n u ≤ δ * (interiorPlaqs N n).card := by
  unfold interiorDefect
  calc
    _ ≤ ∑ _p ∈ interiorPlaqs N n, δ := by
      apply Finset.sum_le_sum
      intro p hp
      have he (k : Fin 4) : 1 - SU2.halfTr (assemble (fun _ => 1) u (nativeEdge p k)) ≤ δ / 16 := by
        obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hp).2 k
        rw [← ha]
        change 1 - SU2.halfTr (Function.extend (nativeActive N) u (fun _ => 1) (nativeActive N a)) ≤ _
        rw [(nativeActive_injective h).extend_apply]
        exact (hu a).le
      change 1 - SU2.halfTr (assemble (fun _ => 1) u (nativeEdge p 0) *
        assemble (fun _ => 1) u (nativeEdge p 1) *
        (assemble (fun _ => 1) u (nativeEdge p 2))⁻¹ *
        (assemble (fun _ => 1) u (nativeEdge p 3))⁻¹) ≤ δ
      rw [mul_assoc, mul_assoc]
      exact (plaquette_defect_four_link_le (δ := δ / 16) (by positivity)
        (he 0) (he 1) (he 2) (he 3)).trans_eq (by ring)
    _ = _ := by simp [mul_comm]

private noncomputable def incidentAction (β : ℝ) (U : TorusLink N → SU2)
    (u : ActiveLink (2*n+2) → SU2) : ℝ :=
  β * ∑ p ∈ incidentPlaqs N n, halfTrace (assemble U u) p

private theorem incidentAction_bounds (h : 2*n+2 < N) {β : ℝ} (hβ : 0 ≤ β)
    (U : TorusLink N → SU2) (u : ActiveLink (2*n+2) → SU2) :
    β * ((interiorPlaqs N n).card - interiorDefect N n u - (crossingPlaqs N n).card) ≤
      incidentAction β U u ∧
    incidentAction β U u ≤
      β * ((interiorPlaqs N n).card - interiorDefect N n u + (crossingPlaqs N n).card) := by
  have hsplit : (∑ p ∈ crossingPlaqs N n, halfTrace (assemble U u) p) +
      (∑ p ∈ interiorPlaqs N n, halfTrace (assemble U u) p) =
      ∑ p ∈ incidentPlaqs N n, halfTrace (assemble U u) p :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hi := interior_defect_eq_of_fill h U u
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hi
  have hcross : |∑ p ∈ crossingPlaqs N n, halfTrace (assemble U u) p| ≤ (crossingPlaqs N n).card := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := crossingPlaqs N n)
      (f := fun p => |halfTrace (assemble U u) p|) (g := fun _ => (1 : ℝ))
      (fun p _ => SU2.abs_halfTr_le_one _))
  have hb := abs_le.mp hcross
  unfold incidentAction
  rw [← hsplit]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith only [hi,hb.1]) hβ,
    mul_le_mul_of_nonneg_left (by linarith only [hi,hb.2]) hβ⟩

/-- A continuous upper envelope for the event `interiorDefect ≥ b`.
It vanishes when `interiorDefect ≤ a`. -/
noncomputable def defectRamp (N n : ℕ) (a b : ℝ) (u : ActiveLink (2*n+2) → SU2) : ℝ :=
  min 1 (max 0 ((interiorDefect N n u - a) / (b - a)))

omit [NeZero N] in
private theorem continuous_halfTrace (U : TorusLink N → SU2) (p : TorusPlaq N) :
    Continuous (fun u : ActiveLink (2*n+2) → SU2 => halfTrace (assemble U u) p) := by
  have he (e : TorusLink N) : Continuous (fun u : ActiveLink (2*n+2) → SU2 => assemble U u e) := by
    by_cases h : ∃ a : ActiveLink (2*n+2), nativeActive N a = e
    · simpa only [assemble, Function.extend_def, dif_pos h] using
        (continuous_apply (Classical.choose h) : Continuous (fun u : ActiveLink (2*n+2) → SU2 =>
          u (Classical.choose h)))
    · simpa only [assemble, Function.extend_def, dif_neg h] using
        (continuous_const : Continuous (fun _ : ActiveLink (2*n+2) → SU2 => U e))
  unfold halfTrace torusPlaqHolonomy
  exact continuous_a0.comp ((((he _).mul (he _)).mul (he _).inv).mul (he _).inv)

omit [NeZero N] in
theorem continuous_interiorDefect : Continuous (interiorDefect N n) :=
  continuous_finsetSum _ (fun p _ => continuous_const.sub (continuous_halfTrace _ p))

omit [NeZero N] in
theorem continuous_defectRamp (a b : ℝ) : Continuous (defectRamp N n a b) :=
  continuous_const.min (continuous_const.max
    ((continuous_interiorDefect.sub continuous_const).div_const _))

private noncomputable def weight (β : ℝ) (U : TorusLink N → SU2)
    (u : ActiveLink (2*n+2) → SU2) : ℝ :=
  Real.exp (incidentAction β U u)

omit [NeZero N] in
private theorem continuous_weight (β : ℝ) (U : TorusLink N → SU2) :
    Continuous (weight (n := n) β U) := by
  unfold weight incidentAction
  exact Real.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum _ (fun p _ => continuous_halfTrace U p)))

private theorem nativeBoxExpect_defectRamp (h : 2*n+2 < N) (β : ℝ)
    (U : TorusLink N → SU2) (a b : ℝ) :
    nativeBoxExpect β U (defectRamp N n a b) =
      (∫ u, defectRamp N n a b u * weight β U u ∂dProdHaar (ActiveLink (2*n+2))) /
        ∫ u, weight β U u ∂dProdHaar (ActiveLink (2*n+2)) := by
  let v : ActiveLink (2*n+2) → SU2 := fun _ => 1
  let C := torusWilsonWeight N β (assemble U v) / weight β U v
  have hv : weight β U v ≠ 0 := (Real.exp_pos _).ne'
  have hc : C ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hv
  have hw (u : ActiveLink (2*n+2) → SU2) :
      torusWilsonWeight N β (assemble U u) = C * weight β U u := by
    have hfu := fullWeight_factor_box h β U u
    have hfv := fullWeight_factor_box h β U v
    rw [boxWilsonAction_activeFill h] at hfu hfv
    change torusWilsonWeight N β (assemble U u) = _ * weight β U u at hfu
    change torusWilsonWeight N β (assemble U v) = _ * weight β U v at hfv
    dsimp only [C]
    rw [hfu, hfv, mul_div_cancel_right₀ _ hv]
  change (∫ u, defectRamp N n a b u * torusWilsonWeight N β (assemble U u)
      ∂dProdHaar (ActiveLink (2*n+2))) /
      (∫ u, torusWilsonWeight N β (assemble U u) ∂dProdHaar (ActiveLink (2*n+2))) = _
  simp_rw [hw, ← mul_assoc, mul_comm _ C, mul_assoc]
  rw [integral_const_mul, integral_const_mul, mul_div_mul_left _ _ hc]

private noncomputable def nearFields (n : ℕ) (δ : ℝ) : Set (ActiveLink (2*n+2) → SU2) :=
  Set.univ.pi (fun _ => linkNeighborhood δ)

private theorem nearFields_measurable (n : ℕ) (δ : ℝ) : MeasurableSet (nearFields n δ) :=
  MeasurableSet.univ_pi (fun _ => (isOpen_lt (continuous_const.sub continuous_a0) continuous_const).measurableSet)

private theorem nearFields_mass (n : ℕ) (δ : ℝ) :
    (dProdHaar (ActiveLink (2*n+2))).real (nearFields n δ) =
      (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (ActiveLink (2*n+2)) := by
  simp only [Measure.real, dProdHaar, nearFields, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    ENNReal.toReal_pow]

/-- The cost of crossing plaquettes in the uniform frozen-exterior estimate. -/
noncomputable def localTailBound (N n : ℕ) (β δ a : ℝ) : ℝ :=
  Real.exp (-β * (a - δ * (interiorPlaqs N n).card - 2 * (crossingPlaqs N n).card)) /
    (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (ActiveLink (2*n+2))

/-- The true frozen-exterior box has a volume-local interior energy tail.
The lower partition bound allows the worst possible signs for the
crossing plaquettes, while the numerator retains their opposite bound. -/
theorem nativeBoxExpect_defectRamp_le (h : 2*n+2 < N) {β δ a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hab : a < b) (U : TorusLink N → SU2) :
    nativeBoxExpect β U (defectRamp N n a b) ≤ localTailBound N n β δ a := by
  let I : ℝ := (interiorPlaqs N n).card
  let B : ℝ := (crossingPlaqs N n).card
  let μ := dProdHaar (ActiveLink (2*n+2))
  let m := (su2Haar.real (linkNeighborhood δ)) ^ Fintype.card (ActiveLink (2*n+2))
  let w := weight (n := n) β U
  have hwI : Integrable w μ :=
    (continuous_weight β U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnumI : Integrable (fun u => defectRamp N n a b u * w u) μ :=
    ((continuous_defectRamp a b).mul (continuous_weight β U)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let C := Real.exp (β * (I - a + B))
  have hnum : (∫ u, defectRamp N n a b u * w u ∂μ) ≤ C := by
    calc
      _ ≤ ∫ _u, C ∂μ := by
        apply integral_mono hnumI (integrable_const C)
        intro u
        by_cases hu : interiorDefect N n u ≤ a
        · simp only [defectRamp, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu)
            (sub_pos.mpr hab).le), min_eq_right zero_le_one, zero_mul]
          exact (Real.exp_pos _).le
        · have hwu : w u ≤ C :=
            Real.exp_le_exp.mpr ((incidentAction_bounds h hβ U u).2.trans
              (mul_le_mul_of_nonneg_left (by linarith only [lt_of_not_ge hu]) hβ))
          exact (mul_le_of_le_one_left (Real.exp_pos _).le (min_le_left _ _)).trans hwu
      _ = C := by simp [μ]
  let L := Real.exp (β * (I - δ * I - B))
  have hden : L * m ≤ ∫ u, w u ∂μ := by
    calc
      _ = ∫ _u in nearFields n δ, L ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, nearFields_mass, smul_eq_mul, mul_comm]
      _ ≤ ∫ u in nearFields n δ, w u ∂μ := by
        apply setIntegral_mono_on (integrable_const L).integrableOn hwI.integrableOn (nearFields_measurable _ _)
        intro u hu
        have hdu := interior_defect_le_of_near h hδ u (fun a => hu a (Set.mem_univ _))
        exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (by linarith only [hdu]) hβ).trans
          (incidentAction_bounds h hβ U u).1)
      _ ≤ _ := setIntegral_le_integral hwI (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
  have hp : 0 < L * m := mul_pos (Real.exp_pos _) (pow_pos (linkNeighborhood_mass_pos hδ) _)
  have nonneg : 0 ≤ ∫ u, defectRamp N n a b u * w u ∂μ :=
    integral_nonneg (fun u => mul_nonneg (le_min zero_le_one (le_max_left _ _)) (Real.exp_pos _).le)
  rw [nativeBoxExpect_defectRamp h, localTailBound]
  change _ ≤ _ / m
  refine ((div_le_div_of_nonneg_left nonneg hp hden).trans
    (div_le_div_of_nonneg_right hnum hp.le)).trans_eq ?_
  change Real.exp _ / (Real.exp _ * m) = _
  rw [← div_div, ← Real.exp_sub]
  congr 2
  ring

/-- The same volume-local interior test is bounded on both full Wilson
torus laws, with the exact crossing cost from the frozen box. -/
theorem fullExpect_defectRamp_le (h : 2*n+2 < N) {β δ a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hab : a < b) :
    torusWilsonExpect N β (fun U => defectRamp N n a b (U ∘ nativeActive N)) ≤
        localTailBound N n β δ a ∧
    diamondWilsonExpect β untwistedSign (fun U => defectRamp N n a b (U ∘ diamondActive N)) ≤
        localTailBound N n β δ a :=
  torusWilsonExpect_le_of_nativeBoxExpect_le h β _ (continuous_defectRamp a b) _
    (nativeBoxExpect_defectRamp_le h hβ hδ hab)

/-- The true box event that the interior defect total exceeds its test
threshold, expressed in active coordinates. -/
def localEnergyEvent (N n : ℕ) (b : ℝ) : Set (ActiveLink (2*n+2) → SU2) :=
  {u | b ≤ interiorDefect N n u}

omit [NeZero N] in
private theorem indicator_le_defectRamp {a b : ℝ} (hab : a < b)
    (u : ActiveLink (2*n+2) → SU2) :
    (localEnergyEvent N n b).indicator (fun _ => (1 : ℝ)) u ≤ defectRamp N n a b u := by
  by_cases hu : u ∈ localEnergyEvent N n b
  · rw [Set.indicator_of_mem hu]
    refine le_min le_rfl ?_
    apply le_trans ?_ (le_max_right _ _)
    exact (le_div_iff₀ (sub_pos.mpr hab)).2 (by
      change b ≤ interiorDefect N n u at hu
      linarith)
  · rw [Set.indicator_of_notMem hu]
    exact le_min zero_le_one (le_max_left _ _)

omit [NeZero N] in
private theorem indicator_integral_le_ramp {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (read : E → (ActiveLink (2*n+2) → SU2)) (hread : Measurable read)
    (w : E → ℝ) (hw : Integrable w μ) (hn : ∀ U, 0 ≤ w U) {a b : ℝ} (hab : a < b) :
    (∫ U, (localEnergyEvent N n b).indicator (fun _ => (1 : ℝ)) (read U) * w U ∂μ) ≤
      ∫ U, defectRamp N n a b (read U) * w U ∂μ := by
  have hInt : Integrable (fun U => defectRamp N n a b (read U) * w U) μ := by
    refine hw.mono' (((continuous_defectRamp (N := N) (n := n) a b).measurable.comp hread).aestronglyMeasurable.mul
      hw.aestronglyMeasurable) (Filter.Eventually.of_forall (fun U => ?_))
    have h0 : 0 ≤ defectRamp N n a b (read U) := le_min zero_le_one (le_max_left _ _)
    have h1 : defectRamp N n a b (read U) ≤ 1 := min_le_left _ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hn U))]
    exact mul_le_of_le_one_left (hn U) h1
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun U => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) (read U)) (hn U))
    hInt (Filter.Eventually.of_forall (fun U => mul_le_mul_of_nonneg_right
      (indicator_le_defectRamp hab (read U)) (hn U)))

private theorem integrable_diamondWeight (β : ℝ) :
    Integrable (diamondWilsonWeight (M := N) (N := N) (L1 := 2*N) (L2 := 2*N) β untwistedSign)
      (dProdHaar (DiamondLink N N (2*N) (2*N))) := by
  have h (p : DiamondPlaq N N (2*N) (2*N)) :
      Continuous (fun U : DiamondConfig N N (2*N) (2*N) => SU2.halfTr (diamondPlaqHolonomy U p)) := by
    have he (k : Fin 4) : Continuous (fun U : DiamondConfig N N (2*N) (2*N) =>
        U (diamondEdge p k)) := continuous_apply _
    exact continuous_a0.comp ((((he 0).mul (he 1)).mul (he 2).inv).mul (he 3).inv)
  have hw : Continuous (diamondWilsonWeight (M := N) (N := N) (L1 := 2*N) (L2 := 2*N) β untwistedSign) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ (fun p _ => continuous_const.mul (h p))))
  exact hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The full untwisted Wilson probabilities of the same local high-energy
event are bounded on both tori. All crossed interactions were retained
in the finite-box weight. -/
theorem fullWilson_localEnergyTail (h : 2*n+2 < N) {β δ a b : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hab : a < b) :
    torusWilsonExpect N β (fun U => (localEnergyEvent N n b).indicator (fun _ => 1)
        (U ∘ nativeActive N)) ≤ localTailBound N n β δ a ∧
    diamondWilsonExpect β untwistedSign (fun U => (localEnergyEvent N n b).indicator (fun _ => 1)
        (U ∘ diamondActive N)) ≤ localTailBound N n β δ a := by
  have hr := fullExpect_defectRamp_le h hβ hδ hab
  constructor
  · refine le_trans ?_ hr.1
    unfold torusWilsonExpect
    apply div_le_div_of_nonneg_right _ (torusWilsonZ_pos N β).le
    exact indicator_integral_le_ramp _ _ (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)) _
      (integrable_torusWilsonWeight N β) (fun U => (torusWilsonWeight_pos N β U).le) hab
  · refine le_trans ?_ hr.2
    unfold diamondWilsonExpect
    apply div_le_div_of_nonneg_right _ (diamondWilsonZ_pos β untwistedSign).le
    exact indicator_integral_le_ramp _ _ (measurable_pi_lambda _ (fun _ => measurable_pi_apply _)) _
      (integrable_diamondWeight β) (fun _ => (Real.exp_pos _).le) hab

#print axioms incidentAction_bounds
#print axioms nativeBoxExpect_defectRamp
#print axioms fullWilson_localEnergyTail

end MathIR.YM.SU2DiamondPeriodicLocalEnergyTail
