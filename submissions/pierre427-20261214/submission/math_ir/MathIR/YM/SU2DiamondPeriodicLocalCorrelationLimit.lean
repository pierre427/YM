import MathIR.YM.SU2DiamondNativeCoverBridge

/-! # Matched local charts for diamond and periodic Wilson expectations -/

open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondNativeCover

namespace MathIR.YM.SU2DiamondPeriodicLocalCorrelationLimit

variable {N : ℕ} [NeZero N]

/-- The anchored cube of integer sites with coordinates in `[0,R]`. -/
def boxSite (N R : ℕ) (x : Fin 4 → Fin (R + 1)) : Torus4D N :=
  fun i => (x i).val

/-- The quotient has no deck identification within a fixed cube of width less
than the native half-period. The proof only uses the first normal coordinate
to rule out the nontrivial deck translate. -/
theorem boxSite_cover_injective {R : ℕ} (hR : R < N) :
    Function.Injective (coverSite ∘ boxSite N R) := by
  have hval (x : Fin 4 → Fin (R + 1)) (i : Fin 4) :
      (boxSite N R x i).val = (x i).val :=
    ZMod.val_natCast_of_lt (by have := (x i).isLt; omega)
  intro x y h
  rcases (coverSite_eq_iff _ _).mp h with hxy | hxy
  · funext i
    apply Fin.ext
    rw [← hval x i, ← hval y i, hxy]
  · have h0 := congrArg (fun z : Torus4D N => (z 0).val) hxy
    rw [hval] at h0
    have hdeck : (deckSite (boxSite N R y) 0).val = (y 0).val + N := by
      simp only [deckSite, true_or, if_true, boxSite]
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by have := (y 0).isLt; omega)]
    rw [hdeck] at h0
    have := (x 0).isLt
    omega

/-- Positive coordinate links indexed by their anchor in the fixed cube. -/
def boxLink (N R : ℕ) (e : (Fin 4 → Fin (R + 1)) × Fin 4) : TorusLink N :=
  (boxSite N R e.1, e.2)

theorem boxLink_cover_injective {R : ℕ} (hR : R < N) :
    Function.Injective (coverLink ∘ boxLink N R) := by
  intro x y h
  refine Prod.ext (boxSite_cover_injective hR (congrArg Prod.fst h)) ?_
  exact congrArg (fun e : DiamondLink N N (2*N) (2*N) => e.2) h

private theorem boxHaarIntegral_eq {R : ℕ} (hR : R < N)
    (F : (((Fin 4 → Fin (R + 1)) × Fin 4) → SU2) → ℝ) (hF : Measurable F) :
    (∫ U, F (fun i => liftField U (boxLink N R i))
        ∂dProdHaar (DiamondLink N N (2*N) (2*N))) =
      (∫ U, F (fun i => U (boxLink N R i)) ∂prodHaar (TorusLink N)) := by
  have hd : Measurable (fun (U : DiamondConfig N N (2*N) (2*N)) i =>
      liftField U (boxLink N R i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (coverLink (boxLink N R i)))
  have hn : Measurable (fun (U : TorusLink N → SU2) i => U (boxLink N R i)) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply (boxLink N R i))
  rw [← integral_map hd.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hn.aemeasurable hF.aestronglyMeasurable,
    productHaar_chart_agreement _ (boxLink_cover_injective hR)]

/-- Exact agreement at `β = 0` for every real observable of a fixed local
link chart. This includes products of Wilson-loop traces when all their links
belong to the chart. -/
theorem boxWilsonExpect_zero_eq {R : ℕ} (hR : R < N)
    (F : (((Fin 4 → Fin (R + 1)) × Fin 4) → SU2) → ℝ) (hF : Measurable F) :
    diamondWilsonExpect (M := N) (N := N) (L1 := 2*N) (L2 := 2*N) 0 untwistedSign
        (fun U => F (fun i => liftField U (boxLink N R i))) =
      torusWilsonExpect N 0 (fun U => F (fun i => U (boxLink N R i))) := by
  simpa [diamondWilsonExpect, torusWilsonExpect, diamondWilsonZ, torusWilsonZ,
    diamondWilsonWeight, torusWilsonWeight] using boxHaarIntegral_eq hR F hF
private abbrev BoxAnchor (R : ℕ) := Fin 4 → Fin R

private def widen {R : ℕ} (x : BoxAnchor R) : Fin 4 → Fin (R + 1) :=
  fun i => (x i).castSucc

private def stepInBox {R : ℕ} (x : BoxAnchor R) (j : Fin 4) : Fin 4 → Fin (R + 1) :=
  Function.update (widen x) j (x j).succ

omit [NeZero N] in
private theorem boxSite_stepInBox {R : ℕ} (x : BoxAnchor R) (j : Fin 4) :
    boxSite N R (stepInBox x j) = torusStep (boxSite N R (widen x)) j := by
  funext i
  by_cases h : i = j
  · subst i
    simp [stepInBox, boxSite, torusStep, torusShift, widen, Nat.cast_succ]
  · simp [stepInBox, boxSite, torusStep, torusShift, h]

/-- A native plaquette whose four link anchors fit in the local chart. -/
def patchPlaq (N R : ℕ) (p : (Fin 4 → Fin R) × Orient4D) : TorusPlaq N :=
  (boxSite N R (widen p.1), p.2)

private def patchHolonomy {R : ℕ} (u : ((Fin 4 → Fin (R + 1)) × Fin 4) → SU2)
    (p : BoxAnchor R × Orient4D) : SU2 :=
  let i := p.2.1.1
  let j := p.2.1.2
  u (widen p.1, i) * u (stepInBox p.1 i, j) * (u (stepInBox p.1 j, i))⁻¹ *
    (u (widen p.1, j))⁻¹

omit [NeZero N] in
private theorem patchHolonomy_eq {R : ℕ} (U : TorusLink N → SU2)
    (p : BoxAnchor R × Orient4D) :
    patchHolonomy (fun e => U (boxLink N R e)) p = torusPlaqHolonomy U (patchPlaq N R p) := by
  simp only [patchHolonomy, torusPlaqHolonomy, patchPlaq, boxLink, boxSite_stepInBox]

private theorem measurable_patchHolonomy {R : ℕ} (p : BoxAnchor R × Orient4D) :
    Measurable (fun u => patchHolonomy u p) := by
  have h (e : (Fin 4 → Fin (R + 1)) × Fin 4) :
      Measurable (fun (u : ((Fin 4 → Fin (R + 1)) × Fin 4) → SU2) => u e) :=
    measurable_pi_apply e
  unfold patchHolonomy
  exact (((h _).mul (h _)).mul (h _).inv).mul (h _).inv

/-- The contribution of any common finite set of interior plaquettes agrees
as a tilted integral, at every coupling. The observable and all four links
in each selected plaquette lie in the same injective patch. -/
theorem boxWilsonPatchIntegral_eq {R : ℕ} (hR : R < N) (β : ℝ)
    (P : Finset ((Fin 4 → Fin R) × Orient4D))
    (F : (((Fin 4 → Fin (R + 1)) × Fin 4) → SU2) → ℝ) (hF : Measurable F) :
    (∫ U, F (fun e => liftField U (boxLink N R e)) *
        Real.exp (β * ∑ p ∈ P, SU2.halfTr (diamondPlaqHolonomy U (coverPlaq (patchPlaq N R p))))
        ∂dProdHaar (DiamondLink N N (2*N) (2*N))) =
      (∫ U, F (fun e => U (boxLink N R e)) *
        Real.exp (β * ∑ p ∈ P, SU2.halfTr (torusPlaqHolonomy U (patchPlaq N R p)))
        ∂prodHaar (TorusLink N)) := by
  have hm : Measurable (fun u => Real.exp (β * ∑ p ∈ P, SU2.halfTr (patchHolonomy u p))) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ (fun p _ =>
        SU2.measurable_halfTr.comp (measurable_patchHolonomy p))))
  simpa only [Pi.mul_apply, patchHolonomy_eq, torusPlaqHolonomy_liftField] using
    boxHaarIntegral_eq hR _ (hF.mul hm)

/-- The normalized free-boundary Wilson expectations also agree when the
same interior plaquettes are retained on both tori. Normalization uses the
preceding integral identity applied to the constant observable. -/
theorem boxWilsonPatchExpect_eq {R : ℕ} (hR : R < N) (β : ℝ)
    (P : Finset ((Fin 4 → Fin R) × Orient4D))
    (F : (((Fin 4 → Fin (R + 1)) × Fin 4) → SU2) → ℝ) (hF : Measurable F) :
    (∫ U, F (fun e => liftField U (boxLink N R e)) *
        Real.exp (β * ∑ p ∈ P, SU2.halfTr (diamondPlaqHolonomy U (coverPlaq (patchPlaq N R p))))
        ∂dProdHaar (DiamondLink N N (2*N) (2*N))) /
      (∫ U, Real.exp (β * ∑ p ∈ P, SU2.halfTr (diamondPlaqHolonomy U (coverPlaq (patchPlaq N R p))))
        ∂dProdHaar (DiamondLink N N (2*N) (2*N))) =
      (∫ U, F (fun e => U (boxLink N R e)) *
        Real.exp (β * ∑ p ∈ P, SU2.halfTr (torusPlaqHolonomy U (patchPlaq N R p)))
        ∂prodHaar (TorusLink N)) /
      (∫ U, Real.exp (β * ∑ p ∈ P, SU2.halfTr (torusPlaqHolonomy U (patchPlaq N R p)))
        ∂prodHaar (TorusLink N)) := by
  have hz := boxWilsonPatchIntegral_eq hR β P (fun _ => (1 : ℝ)) measurable_const
  simp only [one_mul] at hz
  rw [boxWilsonPatchIntegral_eq hR β P F hF, hz]

#print axioms boxSite_cover_injective
#print axioms boxWilsonExpect_zero_eq
#print axioms boxWilsonPatchExpect_eq

end MathIR.YM.SU2DiamondPeriodicLocalCorrelationLimit
