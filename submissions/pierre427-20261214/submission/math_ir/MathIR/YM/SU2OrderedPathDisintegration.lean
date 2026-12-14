import MathIR.YM.WilsonReadoutGeometry
import MathIR.YM.SU2WilsonConditionalCharacterBudget

/-!
# Ordered link selection under the finite Wilson law

The links selected by the ordered path packing use the same incidence
relation as the Wilson action. Conditioning on their complement therefore
gives the existing product conditional law.
-/

set_option autoImplicit false

noncomputable section

namespace MathIR.YM.SU2OrderedPathDisintegration

open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.SU2BipartiteDecimationTwoScaleMixing
open MathIR.YM.SU2MultiscaleBlockUniformGap
open MathIR.YM.SU2WilsonConditionalCharacterBudget

variable {V L : Type*} [DecidableEq L] {src dst : L → V}
  [DecidableEq (Plaq src dst)]

private def activeBoundary (P : Finset (Plaq src dst)) (p : Plaq src dst) : Finset L :=
  if p ∈ P then {p.e1.link, p.e2.link, p.e3.link, p.e4.link} else ∅

private theorem mem_activeBoundary {P : Finset (Plaq src dst)} {p : Plaq src dst} {e : L} :
    e ∈ activeBoundary P p ↔ p ∈ P ∧ PlaqHasLink e p := by
  by_cases hp : p ∈ P <;> simp [activeBoundary, hp, PlaqHasLink, eq_comm]

private theorem activeBoundary_card_le (P : Finset (Plaq src dst)) (p : Plaq src dst) :
    (activeBoundary P p).card ≤ 4 := by
  by_cases hp : p ∈ P
  · rw [activeBoundary, if_pos hp]
    calc
      _ ≤ ({p.e2.link, p.e3.link, p.e4.link} : Finset L).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({p.e3.link, p.e4.link} : Finset L).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ ((1 + 1) + 1) + 1 := by
        have h := Finset.card_insert_le p.e3.link ({p.e4.link} : Finset L)
        simp only [Finset.card_singleton] at h
        omega
  · simp [activeBoundary, hp]

variable [Fintype L]

/-- There is an ordered selection whose complement disintegrates the exact
finite Wilson law and every chosen link has the character budget. The
incidence cap and simple-plaquette hypothesis are
about the plaquettes in that law. The path list records physical link labels
regardless of traversal direction. -/
theorem select_disintegrated_wilson_links
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaq src dst))
    (hdegree : ∀ e, (incPlaqs P e).card ≤ 6)
    (hsimple : ∀ p ∈ P, ∀ e, PlaqHasLink e p → PlaqContainsOnce e p)
    (pins : Finset L) (paths : ℕ → List L) (j : ℕ) :
    let earlier := pins ∪ (Finset.range j).biUnion (fun i => (paths i).toFinset)
    let traversedOnce := (paths j).toFinset.filter fun e => (paths j).count e = 1
    ∃ chosen ⊆ traversedOnce, Disjoint chosen earlier ∧
      (traversedOnce \ earlier).card ≤ 19 * chosen.card ∧
      IsMeasureDisintegration (wilsonMeasure (prodHaar L) β P)
        (decimatedMarginal β P chosen) (bipartiteCondKernel β P chosen) ∧
      ∀ i ∈ chosen, ∀ U, HasSingleLinkCharacterBudget β (singleLinkCondDensity β P chosen i U) := by
  have hinc : ∀ e p, p ∈ incPlaqs P e ↔ e ∈ activeBoundary P p := by
    intro e p
    rw [mem_activeBoundary, incPlaqs, Finset.mem_filter]
  obtain ⟨chosen, hsub, hdisj, hsize, hsep⟩ :=
    WilsonReadoutGeometry.select_ordered_wilson_links (incPlaqs P) (activeBoundary P)
      hinc hdegree (activeBoundary_card_le P) pins paths j
  refine ⟨chosen, hsub, hdisj, hsize, wilsonMeasure_bipartite_disintegration β P chosen ?_ ?_, ?_⟩
  · intro p hp e he f hf hpe hpf
    by_contra hne
    exact hsep e he f hf hne p (mem_activeBoundary.mpr ⟨hp, hpe⟩)
      (mem_activeBoundary.mpr ⟨hp, hpf⟩)
  · exact fun p hp e _ => hsimple p hp e
  · intro i _ U
    refine singleLinkCondDensity_character_series P chosen i U hβ (hdegree i) fun p hp => ?_
    obtain ⟨hpP, hi⟩ := Finset.mem_filter.mp hp
    exact hsimple p hpP i hi

/-- The positively oriented plaquettes of the even periodic four-torus
incident to a given link are covered by the three transverse directions
and two possible base sites. -/
theorem incPlaqs_card_le_six_of_ordered_torus {m : ℕ}
    [DecidableEq (Plaq (torusSrc m) (torusDst m))]
    (P : Finset (Plaq (torusSrc m) (torusDst m)))
    (hP : ∀ p ∈ P, ∃ (x : TorusSite (2 * m)) (μ ν : Dir4), μ < ν ∧ p = torusPlaq m x μ ν)
    (e : TorusLink m) :
    (incPlaqs P e).card ≤ 6 := by
  classical
  let choices := {δ : Dir4 // δ ≠ e.2} × Bool
  let candidate (q : choices) :=
    let δ := q.1.1
    let x := if q.2 then e.1 else e.1 - unitVec m δ
    if e.2 < δ then torusPlaq m x e.2 δ else torusPlaq m x δ e.2
  have he (p : Plaq (torusSrc m) (torusDst m)) (hp : p ∈ incPlaqs P e) :
      p ∈ Finset.univ.image candidate := by
    obtain ⟨hpP, hpe⟩ := Finset.mem_filter.mp hp
    obtain ⟨x, μ, ν, hμν, rfl⟩ := hP p hpP
    rw [plaqHasLink_torusPlaq_iff] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨(⟨ν, hμν.ne'⟩, true), Finset.mem_univ _,
        by simp [candidate, hμν]⟩
    · exact Finset.mem_image.mpr ⟨(⟨μ, hμν.ne⟩, false), Finset.mem_univ _,
        by simp [candidate, hμν.not_gt]⟩
    · exact Finset.mem_image.mpr ⟨(⟨ν, hμν.ne'⟩, false), Finset.mem_univ _,
        by simp [candidate, hμν]⟩
    · exact Finset.mem_image.mpr ⟨(⟨μ, hμν.ne⟩, true), Finset.mem_univ _,
        by simp [candidate, hμν.not_gt]⟩
  have hchoices : Fintype.card choices = 6 := by
    dsimp [choices]
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  exact (Finset.card_le_card he).trans
    ((Finset.card_image_le).trans (by rw [Finset.card_univ, hchoices]))

/-- On the even periodic four-torus, the same ordered selection and
disintegration need only the usual ordered elementary plaquettes. -/
theorem select_disintegrated_wilson_links_torus {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    [DecidableEq (Plaq (torusSrc m) (torusDst m))]
    {β : ℝ} (hβ : 0 ≤ β) (P : Finset (Plaq (torusSrc m) (torusDst m)))
    (hP : ∀ p ∈ P, ∃ (x : TorusSite (2 * m)) (μ ν : Dir4), μ < ν ∧ p = torusPlaq m x μ ν)
    (pins : Finset (TorusLink m)) (paths : ℕ → List (TorusLink m)) (j : ℕ) :
    let earlier := pins ∪ (Finset.range j).biUnion (fun i => (paths i).toFinset)
    let traversedOnce := (paths j).toFinset.filter fun e => @List.count _ (@instBEqOfDecidableEq _ inferInstance) e (paths j) = 1
    ∃ chosen ⊆ traversedOnce, Disjoint chosen earlier ∧
      (traversedOnce \ earlier).card ≤ 19 * chosen.card ∧
      IsMeasureDisintegration (wilsonMeasure (prodHaar (TorusLink m)) β P)
        (decimatedMarginal β P chosen) (bipartiteCondKernel β P chosen) ∧
      ∀ i ∈ chosen, ∀ U, HasSingleLinkCharacterBudget β (singleLinkCondDensity β P chosen i U) := by
  refine select_disintegrated_wilson_links hβ P (incPlaqs_card_le_six_of_ordered_torus P hP)
    ?_ pins paths j
  intro p hp e he
  obtain ⟨x, μ, ν, hμν, rfl⟩ := hP p hp
  exact torusPlaq_containsOnce hm x hμν.ne he

#print axioms select_disintegrated_wilson_links
#print axioms select_disintegrated_wilson_links_torus

end MathIR.YM.SU2OrderedPathDisintegration
