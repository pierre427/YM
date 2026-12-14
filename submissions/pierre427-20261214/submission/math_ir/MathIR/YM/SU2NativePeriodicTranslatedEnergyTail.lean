import MathIR.YM.SU2PeriodicBoxSurfaceCount

/-! # Translated high-energy collar boxes in the native Wilson torus -/

open MeasureTheory
open scoped Classical BigOperators
open MathIR.YM.SU2WilsonMeasureAndGauge (SU2)
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondPeriodicPlaquetteIncidence
open MathIR.YM.SU2DiamondPeriodicBoxSpecification
open MathIR.YM.SU2DiamondPeriodicLocalEnergyTail
open MathIR.YM.SU2DiamondWilsonEnergyDensityTail (linkNeighborhood)
open MathIR.YM.SU2PeriodicBoxSurfaceCount

namespace MathIR.YM.SU2NativePeriodicTranslatedEnergyTail

variable {N : ℕ} [NeZero N]

private def translate {B : Type*} (a : Torus4D N) : Torus4D N × B ≃ Torus4D N × B :=
  (Equiv.addRight a).prodCongr (Equiv.refl B)

/-- Shift every oriented link by the same periodic displacement. -/
def translateField (a : Torus4D N) (U : TorusLink N → SU2) : TorusLink N → SU2 :=
  U ∘ translate a

omit [NeZero N] in
private theorem step_add (a x : Torus4D N) (μ : Fin 4) :
    torusStep (x + a) μ = torusStep x μ + a := by
  funext ν
  by_cases h : ν = μ
  · subst ν
    simp [torusStep, torusShift, add_right_comm]
  · simp [torusStep, torusShift, Function.update_of_ne h]

omit [NeZero N] in
private theorem holonomy_translate (a : Torus4D N) (U : TorusLink N → SU2)
    (p : TorusPlaq N) :
    torusPlaqHolonomy (translateField a U) p = torusPlaqHolonomy U (translate a p) := by
  simp [torusPlaqHolonomy, translateField, translate, step_add]

private theorem weight_translate (β : ℝ) (a : Torus4D N) (U : TorusLink N → SU2) :
    torusWilsonWeight N β (translateField a U) = torusWilsonWeight N β U := by
  unfold torusWilsonWeight
  simp only [holonomy_translate]
  have hs := (translate (B := Orient4D) a).sum_comp
    (fun p => 1 - SU2.halfTr (torusPlaqHolonomy U p))
  rw [hs]

/-- Exact translation invariance of the normalized native Wilson expectation. -/
theorem torusWilsonExpect_translate (β : ℝ) (a : Torus4D N) (F : (TorusLink N → SU2) → ℝ) :
    torusWilsonExpect N β (fun U => F (translateField a U)) = torusWilsonExpect N β F := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusLink N => SU2) (translate (B := Fin 4) a).symm
  have he : ∀ U, e U = translateField a U := by
    intro U
    funext l
    simp [e, translateField, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hmp : MeasurePreserving e (prodHaar (TorusLink N)) (prodHaar (TorusLink N)) :=
    measurePreserving_piCongrLeft (fun _ : TorusLink N => su2Haar) (translate (B := Fin 4) a).symm
  unfold torusWilsonExpect
  congr 1
  have h := hmp.integral_comp' (fun U => F U * torusWilsonWeight N β U)
  simpa only [he, weight_translate] using h

/-- The same exponential estimate holds for every translated copy of the cube. -/
theorem translated_densityTail_exp {n : ℕ} (hN : 2*n+2 < N) (hn : 15 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β)
    (hlog : 16 * (-Real.log (su2Haar.real (linkNeighborhood (1/16)))) ≤ β)
    (a : Torus4D N) :
    let b : ℝ := 3/4 * (interiorPlaqs N n).card
    torusWilsonExpect N β (fun U => (localEnergyEvent N n b).indicator (fun _ => 1)
        (translateField a U ∘ nativeActive N)) ≤
      Real.exp (-(β/4) * (2*(n:ℝ)+1)^4) := by
  intro b
  rw [torusWilsonExpect_translate β a
    (fun U => (localEnergyEvent N n b).indicator (fun _ => 1) (U ∘ nativeActive N))]
  exact (localWilson_densityTail_exp hN hn hβ hlog).1

/-- High interior plaquette energy in one specified translated cube. -/
def translatedEnergyEvent (n : ℕ) (b : ℝ) (a : Torus4D N) : Set (TorusLink N → SU2) :=
  (fun U => translateField a U ∘ nativeActive N) ⁻¹' localEnergyEvent N n b

/-- The translated chart computes the original field's plaquette energy at
the translated plaquette anchors. -/
theorem mem_translatedEnergyEvent_iff {n : ℕ} (hN : 2*n+2 < N)
    (b : ℝ) (a : Torus4D N) (U : TorusLink N → SU2) :
    U ∈ translatedEnergyEvent n b a ↔ b ≤
      ∑ p ∈ interiorPlaqs N n, (1 - SU2.halfTr (torusPlaqHolonomy U (translate a p))) := by
  change b ≤ interiorDefect N n (translateField a U ∘ nativeActive N) ↔ _
  have heq : interiorDefect N n (translateField a U ∘ nativeActive N) =
      ∑ p ∈ interiorPlaqs N n, (1 - SU2.halfTr (torusPlaqHolonomy U (translate a p))) := by
    unfold interiorDefect
    apply Finset.sum_congr rfl
    intro p hp
    let i := nativeActive N (R := 2*n+2)
    let V := translateField a U
    let fill := Function.extend i (V ∘ i) (fun _ => 1)
    have hlink (k : Fin 4) : fill (nativeEdge p k) = V (nativeEdge p k) := by
      obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hp).2 k
      rw [← hc]
      exact (nativeActive_injective hN).extend_apply _ _ c
    have hh : torusPlaqHolonomy fill p = torusPlaqHolonomy V p := by
      change fill (nativeEdge p 0) * fill (nativeEdge p 1) * (fill (nativeEdge p 2))⁻¹ *
        (fill (nativeEdge p 3))⁻¹ = V (nativeEdge p 0) * V (nativeEdge p 1) *
        (V (nativeEdge p 2))⁻¹ * (V (nativeEdge p 3))⁻¹
      rw [hlink, hlink, hlink, hlink]
    change 1 - SU2.halfTr (torusPlaqHolonomy fill p) = _
    rw [hh, holonomy_translate]
  rw [heq]

omit [NeZero N] in
private theorem measurableSet_translatedEnergyEvent (n : ℕ) (b : ℝ) (a : Torus4D N) :
    MeasurableSet (translatedEnergyEvent n b a) :=
  (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
    (measurableSet_le measurable_const continuous_interiorDefect.measurable)

private theorem weightedIndicator_biUnion_le {X K : Type*} [MeasurableSpace X]
    {μ : Measure X} {w : X → ℝ} (hw : Integrable w μ) (hpos : ∀ x, 0 ≤ w x)
    (S : Finset K) (ev : K → Set X) (hm : ∀ a, MeasurableSet (ev a)) :
    (∫ x, (⋃ a ∈ S, ev a).indicator w x ∂μ) ≤
      ∑ a ∈ S, ∫ x, (ev a).indicator w x ∂μ := by
  let union := ⋃ a ∈ S, ev a
  have hmeas : MeasurableSet union := MeasurableSet.biUnion S.countable_toSet (fun a _ => hm a)
  rw [← integral_finsetSum _ (fun a _ => hw.indicator (hm a))]
  refine integral_mono (hw.indicator hmeas)
    (integrable_finsetSum _ (fun a _ => hw.indicator (hm a))) ?_
  intro x
  change union.indicator w x ≤ ∑ a ∈ S, (ev a).indicator w x
  have hp (a : K) : 0 ≤ (ev a).indicator w x := Set.indicator_nonneg (fun y _ => hpos y) x
  by_cases h : x ∈ union
  · obtain ⟨a, h₁⟩ := Set.mem_iUnion.mp h
    obtain ⟨ha, hxa⟩ := Set.mem_iUnion.mp h₁
    rw [Set.indicator_of_mem h]
    calc
      w x = (ev a).indicator w x := (Set.indicator_of_mem hxa _).symm
      _ ≤ ∑ k ∈ S, (ev k).indicator w x :=
        Finset.single_le_sum (f := fun k => (ev k).indicator w x) (fun k _ => hp k) ha
  · rw [Set.indicator_of_notMem h]
    exact Finset.sum_nonneg (fun a _ => hp a)

/-- A finite union certificate for high-energy cubes covering chosen collar
locations. The cost is the number of chosen locations, even if they overlap. -/
theorem translated_densityUnionTail_exp {n : ℕ} (hN : 2*n+2 < N) (hn : 15 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β)
    (hlog : 16 * (-Real.log (su2Haar.real (linkNeighborhood (1/16)))) ≤ β)
    (centers : Finset (Torus4D N)) :
    let b : ℝ := 3/4 * (interiorPlaqs N n).card
    torusWilsonExpect N β ((⋃ a ∈ centers, translatedEnergyEvent n b a).indicator (fun _ => 1)) ≤
      centers.card * Real.exp (-(β/4) * (2*(n:ℝ)+1)^4) := by
  intro b
  let ev := translatedEnergyEvent n b (N := N)
  have hmeas (a) : MeasurableSet (ev a) := measurableSet_translatedEnergyEvent n b a
  have hweight (s : Set (TorusLink N → SU2)) (U : TorusLink N → SU2) :
      s.indicator (fun _ => (1 : ℝ)) U * torusWilsonWeight N β U =
        s.indicator (torusWilsonWeight N β) U := by
    by_cases h : U ∈ s <;> simp [h]
  have hIntegral := weightedIndicator_biUnion_le (integrable_torusWilsonWeight N β)
    (fun U => (torusWilsonWeight_pos N β U).le) centers ev hmeas
  calc
    _ ≤ ∑ a ∈ centers, torusWilsonExpect N β ((ev a).indicator (fun _ => 1)) := by
      unfold torusWilsonExpect
      simp_rw [hweight]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hIntegral (torusWilsonZ_pos N β).le
    _ ≤ ∑ _a ∈ centers, Real.exp (-(β/4) * (2*(n:ℝ)+1)^4) := by
      apply Finset.sum_le_sum
      intro a _
      have heq : (ev a).indicator (fun _ => (1 : ℝ)) =
          fun U => (localEnergyEvent N n b).indicator (fun _ => 1)
            (translateField a U ∘ nativeActive N) := by
        funext U
        by_cases h : translateField a U ∘ nativeActive N ∈ localEnergyEvent N n b <;>
          simp [ev, translatedEnergyEvent, h]
      rw [heq]
      exact translated_densityTail_exp hN hn hβ hlog a
    _ = _ := by simp

#print axioms torusWilsonExpect_translate
#print axioms mem_translatedEnergyEvent_iff
#print axioms translated_densityTail_exp
#print axioms translated_densityUnionTail_exp

end MathIR.YM.SU2NativePeriodicTranslatedEnergyTail
