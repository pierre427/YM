import MathIR.YM.SU2DiamondPeriodicBoxCollar

/-! # Matching normalized Wilson specifications for the whole active box -/

open MeasureTheory
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField
open MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
open MathIR.YM.SU2DiamondNativeCover
open MathIR.YM.SU2DiamondPeriodicLocalCorrelationLimit
open MathIR.YM.SU2DiamondPeriodicBoxCollar

namespace MathIR.YM.SU2DiamondPeriodicBoxSpecification

variable {N R : ℕ} [NeZero N]

private abbrev Chart (R : ℕ) := (Fin 4 → Fin (R + 1)) × Fin 4

/-- Links with anchors strictly between zero and the chart radius. -/
abbrev ActiveLink (R : ℕ) := {x : (Fin 4 → Fin R) × Fin 4 // ∀ i, 0 < (x.1 i).val}

private def activeChart (a : ActiveLink R) : Chart R :=
  (fun i => (a.1.1 i).castSucc, a.1.2)

/-- Embed the active link index into the native torus. -/
def nativeActive (N : ℕ) (a : ActiveLink R) : TorusLink N :=
  interiorLink N a.1.1 a.1.2

/-- The projected active link index on the diamond torus. -/
def diamondActive (N : ℕ) [NeZero N] (a : ActiveLink R) :
    DiamondLink N N (2*N) (2*N) := coverLink (nativeActive N a)

private theorem activeChart_injective : Function.Injective (activeChart (R := R)) := by
  intro a b h
  apply Subtype.ext
  refine Prod.ext ?_ (congrArg (fun e : Chart R => e.2) h)
  funext i
  exact Fin.ext (congrArg (fun e : Chart R => (e.1 i).val) h)

theorem nativeActive_injective (hR : R < N) :
    Function.Injective (nativeActive N (R := R)) := by
  intro a b h
  exact activeChart_injective (boxLink_cover_injective hR (congrArg coverLink h))

theorem diamondActive_injective (hR : R < N) :
    Function.Injective (diamondActive N (R := R)) :=
  (boxLink_cover_injective hR).comp activeChart_injective

/-- Only the exterior links in the collar need agree. The old active-link
values may be different because both are replaced before evaluating a weight. -/
def CollarAgree (U : TorusLink N → SU2) (V : DiamondConfig N N (2*N) (2*N)) : Prop :=
  ∀ e : Chart R, (¬ ∃ a, activeChart a = e) →
    U (boxLink N R e) = V (coverLink (boxLink N R e))

private theorem extend_chart_match (hR : R < N) (U : TorusLink N → SU2)
    (V : DiamondConfig N N (2*N) (2*N)) (hUV : CollarAgree (R := R) U V)
    (u : ActiveLink R → SU2) (e : Chart R) :
    Function.extend (nativeActive N) u U (boxLink N R e) =
      Function.extend (diamondActive N) u V (coverLink (boxLink N R e)) := by
  classical
  by_cases he : ∃ a, activeChart a = e
  · obtain ⟨a,rfl⟩ := he
    exact ((nativeActive_injective hR).extend_apply u U a).trans
      ((diamondActive_injective hR).extend_apply u V a).symm
  · have hd : ¬ ∃ a : ActiveLink R, diamondActive N a = coverLink (boxLink N R e) := by
      rintro ⟨a,ha⟩
      exact he ⟨a, boxLink_cover_injective hR ha⟩
    have hn : ¬ ∃ a : ActiveLink R, nativeActive N a = boxLink N R e := by
      rintro ⟨a,ha⟩
      exact hd ⟨a, congrArg coverLink ha⟩
    rw [Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ hd]
    exact hUV e he

private theorem extend_diff_in_range {A E : Type*} (i : A → E) (u v : A → SU2)
    (U : E → SU2) (e : E)
    (h : Function.extend i u U e ≠ Function.extend i v U e) : ∃ a, i a = e := by
  by_contra hn
  exact h ((Function.extend_apply' _ _ _ hn).trans (Function.extend_apply' _ _ _ hn).symm)

/-- The full Wilson weights at two replacement fields have matching ratios.
The arbitrary reference field `v` makes the statement independent of both
tori's original active-link values. -/
theorem replacementWilsonWeightRatio_match (hR : R < N) (β : ℝ)
    (U : TorusLink N → SU2) (V : DiamondConfig N N (2*N) (2*N))
    (hUV : CollarAgree (R := R) U V) (u v : ActiveLink R → SU2) :
    torusWilsonWeight N β (Function.extend (nativeActive N) u U) /
      torusWilsonWeight N β (Function.extend (nativeActive N) v U) =
    diamondWilsonWeight β untwistedSign (Function.extend (diamondActive N) u V) /
      diamondWilsonWeight β untwistedSign (Function.extend (diamondActive N) v V) := by
  apply boxWilsonWeightRatio_match hR β _ _ _ _ (extend_chart_match hR U V hUV v)
    (extend_chart_match hR U V hUV u)
  · intro e he
    obtain ⟨a,ha⟩ := extend_diff_in_range (nativeActive N) u v U e he
    exact ⟨a.1.1,a.1.2,a.2,ha⟩
  · intro e he
    obtain ⟨a,ha⟩ := extend_diff_in_range (diamondActive N) u v V e he
    exact ⟨a.1.1,a.1.2,a.2,ha⟩

private noncomputable def normalizedExpect {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (w F : E → ℝ) : ℝ :=
  (∫ u, F u * w u ∂μ) / ∫ u, w u ∂μ

private theorem normalizedExpect_div_const {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (w F : E → ℝ) {c : ℝ} (hc : c ≠ 0) :
    normalizedExpect μ (fun u => w u / c) F = normalizedExpect μ w F := by
  simp only [normalizedExpect, ← mul_div_assoc, integral_div]
  exact div_div_div_cancel_right₀ hc _ _

/-- Native finite-box Wilson specification from the full torus weight. -/
noncomputable def nativeBoxExpect (β : ℝ) (U : TorusLink N → SU2)
    (F : (ActiveLink R → SU2) → ℝ) : ℝ :=
  normalizedExpect (dProdHaar (ActiveLink R))
    (fun u => torusWilsonWeight N β (Function.extend (nativeActive N) u U)) F

/-- Diamond finite-box Wilson specification from the full torus weight. -/
noncomputable def diamondBoxExpect (β : ℝ) (V : DiamondConfig N N (2*N) (2*N))
    (F : (ActiveLink R → SU2) → ℝ) : ℝ :=
  normalizedExpect (dProdHaar (ActiveLink R))
    (fun u => diamondWilsonWeight β untwistedSign (Function.extend (diamondActive N) u V)) F

/-- The entire normalized block specification agrees under matched collar
exteriors, at arbitrary coupling. The same product Haar and observable are
used on both sides. -/
theorem boxExpect_match (hR : R < N) (β : ℝ) (U : TorusLink N → SU2)
    (V : DiamondConfig N N (2*N) (2*N)) (hUV : CollarAgree (R := R) U V)
    (F : (ActiveLink R → SU2) → ℝ) :
    nativeBoxExpect β U F = diamondBoxExpect β V F := by
  let v : ActiveLink R → SU2 := fun _ => 1
  let wN := fun u : ActiveLink R → SU2 =>
    torusWilsonWeight N β (Function.extend (nativeActive N) u U)
  let wD := fun u : ActiveLink R → SU2 =>
    diamondWilsonWeight β untwistedSign (Function.extend (diamondActive N) u V)
  have hn : wN v ≠ 0 := (Real.exp_pos _).ne'
  have hd : wD v ≠ 0 := (Real.exp_pos _).ne'
  have hweights : (fun u => wN u / wN v) = fun u => wD u / wD v :=
    funext (fun u => replacementWilsonWeightRatio_match hR β U V hUV u v)
  let μ := dProdHaar (ActiveLink R)
  change normalizedExpect μ wN F = normalizedExpect μ wD F
  rw [← normalizedExpect_div_const μ wN F hn, hweights, normalizedExpect_div_const μ wD F hd]

/-- Every native collar exterior can be represented on the diamond
chart. The chart's injectivity lets us extend without imposing anything on
the exterior beyond the links needed by the specification. -/
theorem exists_collarAgree_diamond (hR : R < N) (U : TorusLink N → SU2) :
    ∃ V, CollarAgree (R := R) U V := by
  let i : Chart R → DiamondLink N N (2*N) (2*N) := coverLink ∘ boxLink N R
  refine ⟨Function.extend i (U ∘ boxLink N R) (fun _ => 1), ?_⟩
  intro e _
  exact ((boxLink_cover_injective hR).extend_apply (U ∘ boxLink N R) (fun _ => 1) e).symm

/-- Both tori give the same range of frozen-exterior block expectations.
An exterior-uniform bound on one side is thus an exterior-uniform bound on
the other. -/
theorem boxExpect_range_eq (hR : R < N) (β : ℝ) (F : (ActiveLink R → SU2) → ℝ) :
    Set.range (fun U : TorusLink N → SU2 => nativeBoxExpect β U F) =
      Set.range (fun V : DiamondConfig N N (2*N) (2*N) => diamondBoxExpect β V F) := by
  ext a
  constructor
  · rintro ⟨U,rfl⟩
    obtain ⟨V,hV⟩ := exists_collarAgree_diamond hR U
    exact ⟨V, (boxExpect_match hR β U V hV F).symm⟩
  · rintro ⟨V,rfl⟩
    have hV : CollarAgree (R := R) (liftField V) V := fun _ _ => rfl
    exact ⟨liftField V, boxExpect_match hR β (liftField V) V hV F⟩

#print axioms replacementWilsonWeightRatio_match
#print axioms boxExpect_match
#print axioms boxExpect_range_eq

end MathIR.YM.SU2DiamondPeriodicBoxSpecification
