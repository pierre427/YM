import MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
import Mathlib.Probability.Independence.Basic

/-! # The native periodic torus and its diamond quotient -/

open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge

namespace MathIR.YM.SU2DiamondNativeCover

variable {N : ℕ} [NeZero N]

private def parityHom (N : ℕ) : ZMod (2 * N) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 N) (ZMod 2)

private lemma parityHom_val (x : ZMod (2*N)) :
    (parityHom N x).val = x.val % 2 := by
  rw [parityHom, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private lemma same_parity_add_sub (a b : ZMod (2 * N)) :
    (a + b).val % 2 = (a - b).val % 2 := by
  rw [← parityHom_val, ← parityHom_val, map_add, map_sub]
  congr 1
  exact (by decide : ∀ x y : ZMod 2, x + y = x - y) _ _

/-- Cover from the native side-`2N` torus to the equal-period diamond torus. -/
def coverSite (x : Torus4D N) : DiamondSite N N (2 * N) (2 * N) :=
  (⟨(x 0 + x 3, x 0 - x 3), same_parity_add_sub (x 0) (x 3)⟩, x 1, x 2)

private lemma deck_half_nonzero : (N : ZMod (2*N)) ≠ 0 := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : N < 2 * N), ZMod.val_zero] at hv
  omega

omit [NeZero N] in
omit [NeZero N] in
private lemma deck_half_add : (N : ZMod (2*N)) + (N : ZMod (2*N)) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- The other lift of each diamond site translates both native normal coordinates by `N`. -/
def deckSite (x : Torus4D N) : Torus4D N :=
  fun i => if i = 0 ∨ i = 3 then x i + N else x i

omit [NeZero N] in
private lemma deck0 (x : Torus4D N) : deckSite x 0 = x 0 + N := by simp [deckSite]
omit [NeZero N] in
private lemma deck1 (x : Torus4D N) : deckSite x 1 = x 1 := by
  simp [deckSite, show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 3 by decide]
omit [NeZero N] in
private lemma deck2 (x : Torus4D N) : deckSite x 2 = x 2 := by
  simp [deckSite, show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 3 by decide]
omit [NeZero N] in
private lemma deck3 (x : Torus4D N) : deckSite x 3 = x 3 + N := by simp [deckSite]

theorem deckSite_ne (x : Torus4D N) : deckSite x ≠ x := by
  intro h
  have hv := congrFun h 0
  rw [deck0] at hv
  apply deck_half_nonzero (N := N)
  exact add_left_cancel (hv.trans (add_zero (x 0)).symm)

theorem coverSite_deck (x : Torus4D N) : coverSite (deckSite x) = coverSite x := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · change deckSite x 0 + deckSite x 3 = x 0 + x 3
      rw [deck0, deck3]
      calc
        _ = (x 0 + x 3) + ((N : ZMod (2*N)) + N) := by ring
        _ = _ := by rw [deck_half_add, add_zero]
    · change deckSite x 0 - deckSite x 3 = x 0 - x 3
      rw [deck0, deck3]
      ring
  · exact Prod.ext (deck1 x) (deck2 x)

theorem coverSite_surjective : Function.Surjective (coverSite (N := N)) := by
  rintro ⟨⟨⟨u,v⟩, hp⟩, b, c⟩
  change u.val % 2 = v.val % 2 at hp
  let a : ℤ := ((u.val : ℤ) + (v.val : ℤ)) / 2
  let d : ℤ := ((u.val : ℤ) - (v.val : ℤ)) / 2
  have ha : a + d = (u.val : ℤ) := by dsimp [a, d]; omega
  have hd : a - d = (v.val : ℤ) := by dsimp [a, d]; omega
  refine ⟨![(a : ZMod (2*N)), b, c, (d : ZMod (2*N))], ?_⟩
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · change (a : ZMod (2*N)) + (d : ZMod (2*N)) = u
      rw [← Int.cast_add, ha, Int.cast_natCast, ZMod.natCast_zmod_val]
    · change (a : ZMod (2*N)) - (d : ZMod (2*N)) = v
      rw [← Int.cast_sub, hd, Int.cast_natCast, ZMod.natCast_zmod_val]
  · rfl

/-- Exactly two preimages, identified by the explicit half-period translation. -/
theorem coverSite_eq_iff (x y : Torus4D N) :
    coverSite x = coverSite y ↔ x = y ∨ x = deckSite y := by
  constructor
  · intro h
    have ha : x 0 + x 3 = y 0 + y 3 := congrArg (fun z : DiamondSite N N (2*N) (2*N) => z.1.1.1) h
    have hs : x 0 - x 3 = y 0 - y 3 := congrArg (fun z : DiamondSite N N (2*N) (2*N) => z.1.1.2) h
    have h1 : x 1 = y 1 := congrArg (fun z : DiamondSite N N (2*N) (2*N) => z.2.1) h
    have h2 : x 2 = y 2 := congrArg (fun z : DiamondSite N N (2*N) (2*N) => z.2.2) h
    let d := x 0 - y 0
    have hd : x 3 - y 3 = d := by dsimp [d]; linear_combination -hs
    have hd0 : d + d = 0 := by dsimp [d] at hd ⊢; linear_combination ha - hd
    have hv := (ZMod.neg_eq_self_iff d).mp (neg_eq_iff_add_eq_zero.mpr hd0)
    have hdl : d = 0 ∨ d = (N : ZMod (2*N)) := by
      rcases hv with h | h
      · exact Or.inl h
      · right
        have he : d.val = N := by omega
        rw [← ZMod.natCast_zmod_val d, he]
    rcases hdl with h | h
    · left
      have h0 : x 0 = y 0 := sub_eq_zero.mp h
      have h3 : x 3 = y 3 := sub_eq_zero.mp (hd.trans h)
      funext i
      fin_cases i <;> assumption
    · right
      have h0 : x 0 = deckSite y 0 := by
        rw [deck0]
        change x 0 - y 0 = (N : ZMod (2*N)) at h
        linear_combination h
      have h3 : x 3 = deckSite y 3 := by
        rw [deck3]
        linear_combination hd.trans h
      have h1' := h1.trans (deck1 y).symm
      have h2' := h2.trans (deck2 y).symm
      funext i
      fin_cases i <;> assumption
  · rintro (rfl | rfl)
    · rfl
    · exact coverSite_deck y


/-- Native unit links project to diamond unit links with the same edge direction. -/
theorem coverSite_step (x : Torus4D N) (i : Fin 4) :
    coverSite (torusStep x i) = stepSite (coverSite x) i := by
  fin_cases i
  all_goals
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext <;>
        simp (config := { decide := true }) [coverSite, stepSite, torusStep, torusShift,
          Function.update_of_ne] <;> ring
    · apply Prod.ext <;>
        simp (config := { decide := true }) [coverSite, stepSite, torusStep, torusShift,
          Function.update_of_ne]

private def nativeReflectSite (x : Torus4D N) : Torus4D N := x ∘ swap03

theorem coverSite_reflect (x : Torus4D N) :
    coverSite (nativeReflectSite x) = diagReflSite (coverSite x) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · change x 3 + x 0 = x 0 + x 3
      exact add_comm _ _
    · change x 3 - x 0 = -(x 0 - x 3)
      ring
  · rfl

def coverLink (l : TorusLink N) : DiamondLink N N (2*N) (2*N) :=
  (coverSite l.1, l.2)

def coverPlaq (p : TorusPlaq N) : DiamondPlaq N N (2*N) (2*N) :=
  (coverSite p.1, p.2)

/-- Pullback of a diamond field along the oriented-link cover. -/
def liftField (U : DiamondConfig N N (2*N) (2*N)) (l : TorusLink N) : SU2 := U (coverLink l)

theorem coverLink_surjective : Function.Surjective (coverLink (N := N)) := by
  rintro ⟨x,i⟩
  obtain ⟨y, rfl⟩ := coverSite_surjective x
  exact ⟨(y,i), rfl⟩

theorem coverPlaq_surjective : Function.Surjective (coverPlaq (N := N)) := by
  rintro ⟨x,o⟩
  obtain ⟨y, rfl⟩ := coverSite_surjective x
  exact ⟨(y,o), rfl⟩

/-- Every signed or unsigned plaquette action can be compared on a lifted field
using precisely the same holonomy, orientation, and link directions. -/
theorem torusPlaqHolonomy_liftField (U : DiamondConfig N N (2*N) (2*N))
    (p : TorusPlaq N) :
    torusPlaqHolonomy (liftField U) p = diamondPlaqHolonomy U (coverPlaq p) := by
  simp only [torusPlaqHolonomy, diamondPlaqHolonomy, liftField, coverLink, coverPlaq, coverSite_step]

private def deckPlaq (p : TorusPlaq N) : TorusPlaq N := (deckSite p.1, p.2)

private lemma coverPlaq_eq_iff (p q : TorusPlaq N) :
    coverPlaq p = coverPlaq q ↔ p = q ∨ p = deckPlaq q := by
  constructor
  · intro h
    have ho : p.2 = q.2 := congrArg (fun r : DiamondPlaq N N (2*N) (2*N) => r.2) h
    have hx : coverSite p.1 = coverSite q.1 := congrArg Prod.fst h
    rcases (coverSite_eq_iff _ _).mp hx with he | he
    · exact Or.inl (Prod.ext he ho)
    · exact Or.inr (Prod.ext he ho)
  · rintro (rfl | rfl)
    · rfl
    · exact Prod.ext (coverSite_deck q.1) rfl

private lemma deckPlaq_ne (p : TorusPlaq N) : deckPlaq p ≠ p :=
  fun h => deckSite_ne p.1 (congrArg Prod.fst h)

/-- A plaquette sum evaluated on a lift counts each diamond plaquette twice. -/
theorem sum_coverPlaq (F : DiamondPlaq N N (2*N) (2*N) → ℝ) :
    (∑ p : TorusPlaq N, F (coverPlaq p)) = 2 * ∑ q, F q := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ coverPlaq F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨p, rfl⟩ := coverPlaq_surjective q
  have he : (Finset.univ.filter fun x : TorusPlaq N => coverPlaq x = coverPlaq p) =
      {p, deckPlaq p} := by
    ext z
    simp [coverPlaq_eq_iff z p]
  rw [he, Finset.sum_insert (by simpa using (deckPlaq_ne p).symm),
    Finset.sum_singleton, two_mul]

/-- Lifted configurations have twice the diamond trace action. In defect
normalization, they also carry the native constant plaquette factor. -/
theorem torusWilsonWeight_liftField (β : ℝ) (U : DiamondConfig N N (2*N) (2*N)) :
    torusWilsonWeight N β (liftField U) =
      Real.exp (-β * (Fintype.card (TorusPlaq N) : ℝ)) *
        diamondWilsonWeight (2 * β) (fun _ => 1) U := by
  unfold torusWilsonWeight diamondWilsonWeight
  simp only [torusPlaqHolonomy_liftField, one_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    sum_coverPlaq (fun q => SU2.halfTr (diamondPlaqHolonomy U q)), ← Real.exp_add]
  congr 1
  ring

private noncomputable def quatFromNat (n : ℕ) : SU2 :=
  let t : ℝ := 1 / ((n : ℝ) + 1)
  ⟨t, Real.sqrt (1 - t ^ 2), 0, 0, by
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hs : 0 ≤ 1 - t ^ 2 := by nlinarith
    rw [Real.sq_sqrt hs]
    ring⟩

private lemma haar_null_singleton (g : SU2) : su2Haar {g} = 0 := by
  letI : Infinite SU2 := Infinite.of_injective quatFromNat (by
    intro i j h
    have ha := congrArg SU2.a0 h
    change 1 / ((i : ℝ) + 1) = 1 / ((j : ℝ) + 1) at ha
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hi, hj] at ha
    have hval : (i : ℝ) = (j : ℝ) := by linarith
    exact_mod_cast hval)
  rw [Measure.haar_singleton su2Haar]
  by_contra h
  have hinf := (Set.infinite_univ : (Set.univ : Set SU2).Infinite).meas_eq_top
    ⟨su2Haar {(1 : SU2)}, h, fun x _ => (Measure.haar_singleton su2Haar x).ge⟩
  simp at hinf

private lemma prodHaar_reindex {D E : Type*} [Fintype D] [Fintype E]
    (f : D → E) (hf : Function.Injective f) :
    MeasurePreserving (fun (U : E → SU2) d => U (f d)) (prodHaar E) (prodHaar D) := by
  let μ : E → Measure SU2 := fun _ => su2Haar
  have hind : ProbabilityTheory.iIndepFun (fun (e : E) (U : E → SU2) => U e) (prodHaar E) :=
    ProbabilityTheory.iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hm (d : D) : Measurable (fun U : E → SU2 => U (f d)) := measurable_pi_apply (f d)
  have hmap := (hind.precomp hf).map_fun_eq_pi_map (fun d => (hm d).aemeasurable)
  refine ⟨measurable_pi_lambda _ hm, ?_⟩
  rw [hmap]
  change Measure.pi (fun d : D => (Measure.pi μ).map (Function.eval (f d))) = prodHaar D
  congr 1
  funext d
  exact (measurePreserving_eval μ (f d)).map_eq

/-- Any choice of native links whose cover images are distinct has the same
product Haar law on its selected coordinates before and after pullback. -/
theorem productHaar_chart_agreement {E : Type*} [Fintype E] (chart : E → TorusLink N)
    (hchart : Function.Injective (coverLink ∘ chart)) :
    (dProdHaar (DiamondLink N N (2*N) (2*N))).map
        (fun U i => liftField U (chart i)) =
      (prodHaar (TorusLink N)).map (fun U i => U (chart i)) := by
  have hraw : Function.Injective chart := fun _ _ h => hchart (congrArg coverLink h)
  exact (prodHaar_reindex (coverLink ∘ chart) hchart).map_eq.trans
    (prodHaar_reindex chart hraw).map_eq.symm

private def equalityEvent {E : Type*} (a b : E) : Set (E → SU2) :=
  { U | U a = U b }

private lemma measurableSet_equalityEvent {E : Type*} (a b : E) :
    MeasurableSet (equalityEvent a b) :=
  measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b)

private lemma prodHaar_equalityEvent_zero {E : Type*} [Fintype E] {a b : E} (hab : a ≠ b) :
    prodHaar E (equalityEvent a b) = 0 := by
  let f : Fin 2 → E := ![a,b]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hab h)
    · exact False.elim (hab h.symm)
    · rfl
  have hpair : MeasurePreserving (fun U : E → SU2 => (U a, U b)) (prodHaar E)
      (su2Haar.prod su2Haar) :=
    (measurePreserving_finTwoArrow su2Haar).comp (prodHaar_reindex f hf)
  have hd : (su2Haar.prod su2Haar) (Set.diagonal SU2) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have he (g : SU2) : Prod.mk g ⁻¹' Set.diagonal SU2 = {g} := by
      ext q
      change (g = q) ↔ q ∈ ({g} : Set SU2)
      simp [eq_comm]
    simp only [he, haar_null_singleton, lintegral_zero]
  have hm := hpair.measure_preimage (s := Set.diagonal SU2) measurableSet_diagonal.nullMeasurableSet
  exact hm.trans hd

private def witnessLink (N : ℕ) : TorusLink N := (fun _ => 0, 1)

private def otherWitnessLink (N : ℕ) : TorusLink N := (deckSite (witnessLink N).1, 1)

/-- The native Wilson law, expressed as a normalized density over product Haar. -/
noncomputable def nativeWilsonLaw (N : ℕ) [NeZero N] (β : ℝ) :
    Measure (TorusLink N → SU2) :=
  (ENNReal.ofReal (torusWilsonZ N β))⁻¹ •
    (prodHaar (TorusLink N)).withDensity (fun U => ENNReal.ofReal (torusWilsonWeight N β U))

theorem nativeWilsonLaw_probability (β : ℝ) : IsProbabilityMeasure (nativeWilsonLaw N β) := by
  refine ⟨?_⟩
  unfold nativeWilsonLaw
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_torusWilsonWeight N β)
      (Filter.Eventually.of_forall fun U => (torusWilsonWeight_pos N β U).le)]
  change (ENNReal.ofReal (torusWilsonZ N β))⁻¹ * ENNReal.ofReal (torusWilsonZ N β) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (torusWilsonZ_pos N β)) ENNReal.ofReal_ne_top

/-- The normalized law used in the singularity theorem has the native
torus expectation as its integral. -/
theorem nativeWilsonLaw_integral (β : ℝ) (F : (TorusLink N → SU2) → ℝ) :
    (∫ U, F U ∂nativeWilsonLaw N β) = torusWilsonExpect N β F := by
  unfold nativeWilsonLaw torusWilsonExpect
  rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    ((measurable_torusWilsonWeight N β).ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F]
  simp_rw [ENNReal.toReal_ofReal (torusWilsonWeight_pos N β _).le, smul_eq_mul]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (torusWilsonZ_pos N β).le]
  simp_rw [mul_comm (torusWilsonWeight N β _)]
  rw [div_eq_inv_mul]

private lemma nativeWilsonLaw_ac (β : ℝ) :
    nativeWilsonLaw N β ≪ prodHaar (TorusLink N) := by
  intro s h
  unfold nativeWilsonLaw
  rw [Measure.smul_apply, withDensity_absolutelyContinuous _ _ h, smul_zero]

/-- Every law lifted from the quotient is singular relative to the native
Wilson law. Deck-paired native links coincide for the lift and almost surely
differ in the actual native law. -/
theorem liftField_mutuallySingular_nativeWilson (β : ℝ)
    (ν : Measure (DiamondConfig N N (2*N) (2*N))) :
    ν.map liftField ⟂ₘ nativeWilsonLaw N β := by
  let a := witnessLink N
  let b := otherWitnessLink N
  have hab : a ≠ b := fun h => deckSite_ne a.1 (congrArg Prod.fst h).symm
  have hnot : nativeWilsonLaw N β (equalityEvent a b) = 0 :=
    nativeWilsonLaw_ac β (prodHaar_equalityEvent_zero hab)
  have hmeas : Measurable (liftField (N := N)) :=
    measurable_pi_lambda _ fun l => measurable_pi_apply (coverLink l)
  have hcover : coverLink a = coverLink b :=
    Prod.ext (coverSite_deck a.1).symm rfl
  have hpre : liftField ⁻¹' (equalityEvent a b)ᶜ = ∅ := by
    ext U
    have h : U (coverLink a) = U (coverLink b) := congrArg U hcover
    simp [equalityEvent, liftField, h]
  refine ⟨(equalityEvent a b)ᶜ, (measurableSet_equalityEvent a b).compl, ?_, ?_⟩
  · rw [Measure.map_apply hmeas (measurableSet_equalityEvent a b).compl, hpre, measure_empty]
  · simpa only [compl_compl] using hnot

#print axioms coverSite_surjective
#print axioms coverSite_eq_iff
#print axioms torusPlaqHolonomy_liftField
#print axioms torusWilsonWeight_liftField
#print axioms productHaar_chart_agreement
#print axioms nativeWilsonLaw_probability
#print axioms nativeWilsonLaw_integral
#print axioms liftField_mutuallySingular_nativeWilson

end MathIR.YM.SU2DiamondNativeCover
