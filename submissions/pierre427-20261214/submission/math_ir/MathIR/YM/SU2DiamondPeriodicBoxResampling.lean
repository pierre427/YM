import MathIR.YM.SU2DiamondPeriodicBoxSpecification

/-! # Full Wilson expectations as averages of the active-box specification -/

open MeasureTheory
open scoped Classical
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondPeriodicBoxSpecification
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence

namespace MathIR.YM.SU2DiamondPeriodicBoxResampling

/-- Links outside the range of an active link chart. -/
abbrev Exterior {A E : Type*} (i : A → E) := {e : E // ¬ ∃ a, i a = e}

/-- Complete an exterior configuration by filling the active coordinates
with the identity before resampling them independently. -/
noncomputable def pinExterior {A E : Type*} (i : A → E) (z : Exterior i → SU2) :
    E → SU2 :=
  fun e => if h : ¬ ∃ a, i a = e then z ⟨e,h⟩ else 1

/-- Split independent coordinates for a Bochner-integrable observable.
The exterior completion only prescribes coordinates outside the active range. -/
theorem integral_pi_split {A E G B : Type*} [Fintype A] [Fintype E]
    [MeasurableSpace G] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (i : A → E) (hi : Function.Injective i)
    (fill : (Exterior i → G) → E → G)
    (hfill : ∀ z (x : Exterior i), fill z x.1 = z x)
    (H : (E → G) → B) (hH : Integrable H (Measure.pi (fun _ : E => μ))) :
    (∫ U, H U ∂Measure.pi (fun _ : E => μ)) =
      ∫ z, (∫ u, H (Function.extend i u (fill z)) ∂Measure.pi (fun _ : A => μ))
        ∂Measure.pi (fun _ : Exterior i => μ) := by
  let p : E → Prop := fun e => ∃ a, i a = e
  let e : A ≃ Subtype p := Equiv.ofInjective i hi
  let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : E => G) p
  let T := MeasurableEquiv.piCongrLeft (fun _ : A => G) e.symm
  let M := S.trans (T.prodCongr (MeasurableEquiv.refl _))
  have hS : MeasurePreserving S (Measure.pi (fun _ : E => μ))
      ((Measure.pi (fun _ : Subtype p => μ)).prod (Measure.pi (fun _ : Exterior i => μ))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : E => μ) p
  have hT : MeasurePreserving T (Measure.pi (fun _ : Subtype p => μ)) (Measure.pi (fun _ : A => μ)) :=
    measurePreserving_piCongrLeft (fun _ : A => μ) e.symm
  have hM : MeasurePreserving M (Measure.pi (fun _ : E => μ))
      ((Measure.pi (fun _ : A => μ)).prod (Measure.pi (fun _ : Exterior i => μ))) :=
    (hT.prod (MeasurePreserving.id _)).comp hS
  have hfirst (U : E → G) (a : A) : (M U).1 a = U (i a) := by
    change (Equiv.piCongrLeft (fun _ : A => G) e.symm (fun x : Subtype p => U x.1)) a = _
    rw [← e.symm_apply_apply a, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]
    rfl
  have hsecond (U : E → G) (z : Exterior i) : (M U).2 z = U z.1 := rfl
  have hjoin (u : A → G) (z : Exterior i → G) :
      M.symm (u,z) = Function.extend i u (fill z) := by
    apply M.injective
    rw [M.apply_symm_apply]
    apply Prod.ext
    · funext a
      rw [hfirst, hi.extend_apply]
    · funext x
      rw [hsecond, Function.extend_apply' _ _ _ x.2]
      exact (hfill z x).symm
  have hI : Integrable (fun x => H (M.symm x))
      ((Measure.pi (fun _ : A => μ)).prod (Measure.pi (fun _ : Exterior i => μ))) := hM.symm.integrable_comp_of_integrable hH
  rw [← hM.symm.integral_comp' H, integral_prod_symm _ hI]
  simp only [hjoin]
  rfl

#print axioms integral_pi_split

/-- Split product Haar integration into independent active and exterior fields. -/
theorem integral_haar_split {A E : Type*} [Fintype A] [Fintype E]
    (i : A → E) (hi : Function.Injective i) (H : (E → SU2) → ℝ)
    (hH : Integrable H (dProdHaar E)) :
    (∫ U, H U ∂dProdHaar E) =
      ∫ z, (∫ u, H (Function.extend i u (pinExterior i z)) ∂dProdHaar A)
        ∂dProdHaar (Exterior i) := by
  apply integral_pi_split su2Haar i hi (pinExterior i) _ H hH
  intro z x
  simp [pinExterior, x.2]

/-- The conditional partition function for one specified exterior. -/
noncomputable def exteriorZ {A E : Type*} [Fintype A] (i : A → E)
    (w : (E → SU2) → ℝ) (z : Exterior i → SU2) : ℝ :=
  ∫ u, w (Function.extend i u (pinExterior i z)) ∂dProdHaar A

/-- The unnormalized numerator of the frozen-exterior specification. -/
noncomputable def exteriorNumerator {A E : Type*} [Fintype A] (i : A → E)
    (w : (E → SU2) → ℝ) (F : (A → SU2) → ℝ) (z : Exterior i → SU2) : ℝ :=
  ∫ u, F u * w (Function.extend i u (pinExterior i z)) ∂dProdHaar A

variable {N R : ℕ} [NeZero N]

private theorem continuous_plaquette_trace {E : Type*} (e : Fin 4 → E) :
    Continuous (fun U : E → SU2 =>
      SU2.halfTr (U (e 0) * U (e 1) * (U (e 2))⁻¹ * (U (e 3))⁻¹)) := by
  have h (j : Fin 4) : Continuous (fun U : E → SU2 => U (e j)) := continuous_apply _
  exact continuous_a0.comp ((((h 0).mul (h 1)).mul (h 2).inv).mul (h 3).inv)

private theorem continuous_nativeWeight (β : ℝ) :
    Continuous (torusWilsonWeight N β) := by
  unfold torusWilsonWeight
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun p _ => continuous_const.sub (continuous_plaquette_trace (nativeEdge p))))

private theorem continuous_diamondWeight (β : ℝ) :
    Continuous (diamondWilsonWeight (M := N) (N := N) (L1 := 2*N) (L2 := 2*N) β untwistedSign) := by
  unfold diamondWilsonWeight
  exact Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_plaquette_trace (diamondEdge p))))

private theorem continuous_restrict {A E : Type*} (i : A → E) :
    Continuous (fun U : E → SU2 => U ∘ i) :=
  continuous_pi fun _ => continuous_apply _

private theorem continuous_extend {A E : Type*} (i : A → E) (U : E → SU2) :
    Continuous (fun u : A → SU2 => Function.extend i u U) := by
  apply continuous_pi
  intro e
  by_cases h : ∃ a, i a = e
  · simpa only [Function.extend_def, dif_pos h] using
      (continuous_apply (Classical.choose h) : Continuous (fun u : A → SU2 => u (Classical.choose h)))
  · simpa only [Function.extend_def, dif_neg h] using
      (continuous_const : Continuous (fun _ : A → SU2 => U e))

private theorem integral_positive {A : Type*} [Fintype A] {w : (A → SU2) → ℝ}
    (hw : Integrable w (dProdHaar A)) (hp : ∀ u, 0 < w u) :
    0 < ∫ u, w u ∂dProdHaar A := by
  rw [integral_pos_iff_support_of_nonneg (fun u => (hp u).le) hw]
  have hs : Function.support w = Set.univ := Set.eq_univ_of_forall (fun u => (hp u).ne')
  simp [hs]

private theorem full_expect_le {A E : Type*} [Fintype A] [Fintype E]
    (i : A → E) (hi : Function.Injective i) (w : (E → SU2) → ℝ)
    (hw : Continuous w) (hp : ∀ U, 0 < w U)
    (F : (A → SU2) → ℝ) (hF : Continuous F) (c : ℝ)
    (hc : ∀ z, exteriorNumerator i w F z / exteriorZ i w z ≤ c) :
    (∫ U, F (U ∘ i) * w U ∂dProdHaar E) / (∫ U, w U ∂dProdHaar E) ≤ c := by
  let H := fun U => (c - F (U ∘ i)) * w U
  have hwI := hw.integrable_of_hasCompactSupport (μ := dProdHaar E) (HasCompactSupport.of_compactSpace _)
  have hFI : Integrable (fun U => F (U ∘ i) * w U) (dProdHaar E) :=
    ((hF.comp (continuous_restrict i)).mul hw).integrable_of_hasCompactSupport
    (μ := dProdHaar E) (HasCompactSupport.of_compactSpace _)
  have hH : Integrable H (dProdHaar E) :=
    ((continuous_const.sub (hF.comp (continuous_restrict i))).mul hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ ∫ U, H U ∂dProdHaar E := by
    rw [integral_haar_split i hi H hH]
    apply integral_nonneg
    intro z
    let w' := fun u => w (Function.extend i u (pinExterior i z))
    have hval : Continuous w' := hw.comp (continuous_extend i (pinExterior i z))
    have hw' := hval.integrable_of_hasCompactSupport (μ := dProdHaar A) (HasCompactSupport.of_compactSpace _)
    have hpI : Integrable (fun u => F u * w' u) (dProdHaar A) :=
      (hF.mul hval).integrable_of_hasCompactSupport
      (μ := dProdHaar A) (HasCompactSupport.of_compactSpace _)
    have hZ : 0 < exteriorZ i w z := integral_positive hw' (fun _ => hp _)
    have hle := (div_le_iff₀ hZ).mp (hc z)
    simp only [H, Function.extend_comp hi, sub_mul]
    change 0 ≤ ∫ u, c * w' u - F u * w' u ∂dProdHaar A
    rw [integral_sub (hw'.const_mul c) hpI, integral_const_mul]
    exact sub_nonneg.mpr hle
  apply (div_le_iff₀ (integral_positive hwI hp)).mpr
  simp only [H, sub_mul] at hnonneg
  rw [integral_sub (hwI.const_mul c) hFI, integral_const_mul] at hnonneg
  exact sub_nonneg.mp hnonneg

/-- A common bound on all frozen-collar expectations bounds both full
untwisted torus expectations, regardless of their exterior marginals. It
suffices to bound the native box because both specifications have the same
range over exterior configurations. -/
theorem torusWilsonExpect_le_of_nativeBoxExpect_le (hR : R < N) (β : ℝ)
    (F : (ActiveLink R → SU2) → ℝ) (hF : Continuous F) (c : ℝ)
    (hc : ∀ U : TorusLink N → SU2, nativeBoxExpect β U F ≤ c) :
    torusWilsonExpect N β (fun U => F (U ∘ nativeActive N)) ≤ c ∧
    diamondWilsonExpect β untwistedSign (fun U => F (U ∘ diamondActive N)) ≤ c := by
  constructor
  · exact full_expect_le _ (nativeActive_injective hR) _ (continuous_nativeWeight β)
      (fun U => torusWilsonWeight_pos N β U) F hF c
      (fun z => hc (pinExterior _ z))
  · apply full_expect_le _ (diamondActive_injective hR) _ (continuous_diamondWeight β)
      (fun _ => Real.exp_pos _) F hF c
    intro z
    let V := pinExterior (diamondActive N (R := R)) z
    have hv : CollarAgree (R := R) (MathIR.YM.SU2DiamondNativeCover.liftField V) V :=
      fun _ _ => rfl
    have hV := hc (MathIR.YM.SU2DiamondNativeCover.liftField V)
    rw [boxExpect_match hR β _ V hv F] at hV
    exact hV

/-- Any common interval containing the native frozen-exterior expectations
also contains both full torus expectations. -/
theorem torusWilsonExpect_mem_Icc_of_nativeBoxExpect_mem_Icc (hR : R < N) (β : ℝ)
    (F : (ActiveLink R → SU2) → ℝ) (hF : Continuous F) (a b : ℝ)
    (h : ∀ U : TorusLink N → SU2, nativeBoxExpect β U F ∈ Set.Icc a b) :
    torusWilsonExpect N β (fun U => F (U ∘ nativeActive N)) ∈ Set.Icc a b ∧
    diamondWilsonExpect β untwistedSign (fun U => F (U ∘ diamondActive N)) ∈ Set.Icc a b := by
  have hupper := torusWilsonExpect_le_of_nativeBoxExpect_le hR β F hF b (fun U => (h U).2)
  have hneg (U : TorusLink N → SU2) :
      nativeBoxExpect β U (fun u => -F u) = -nativeBoxExpect β U F := by
    change (∫ u, -F u * _ ∂dProdHaar (ActiveLink R)) / _ =
      -((∫ u, F u * _ ∂dProdHaar (ActiveLink R)) / _)
    simp only [neg_mul, integral_neg, neg_div]
  have hlower := torusWilsonExpect_le_of_nativeBoxExpect_le hR β (fun u => -F u) hF.neg (-a)
    (fun U => by rw [hneg]; exact neg_le_neg (h U).1)
  simp only [torusWilsonExpect, diamondWilsonExpect, neg_mul, integral_neg, neg_div,
    neg_le_neg_iff] at hlower
  exact ⟨⟨hlower.1, hupper.1⟩, ⟨hlower.2, hupper.2⟩⟩

#print axioms integral_haar_split
#print axioms torusWilsonExpect_mem_Icc_of_nativeBoxExpect_mem_Icc

end MathIR.YM.SU2DiamondPeriodicBoxResampling
