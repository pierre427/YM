import MathIR.YM.SU2WilsonCheckerboardPlaquetteGeometry
import MathIR.YM.SU2WilsonCheckerboardPlaquettePacking
import MathIR.YM.SU2WilsonPlaquetteRowDirichlet

/-!
# Sharp fixed-direction Wilson plaquette packing and native dissipation

The periodic checkerboard of first x-links attains the incidence capacity
for parallel x-directed pivots. The original Wilson product refresh gives
the simultaneous coefficient floor at every positive lag.
-/

set_option autoImplicit false

namespace MathIR.YM.SU2WilsonCheckerboardPlaquetteDirichlet

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs)
open MathIR.YM.SU2WilsonCheckerboardPlaquetteGeometry
open MathIR.YM.SU2WilsonCheckerboardPlaquettePacking
open MathIR.YM.SU2WilsonNestedBlockingInstantiation (doobDissip)
open MathIR.YM.SU2WilsonPlaquetteRowDirichlet
  (plaquetteRowDissipationFloor rescaledPlaquetteFamily_doobDissip_ge)
open MathIR.YM.SU2WilsonPlaquetteRowRefresh (plaquettePivotEdges plaquettePivotEdges_pairwise)
open MathIR.YM.WilsonTimeMomentCertificate (centeredBarePlaquetteDefect)

noncomputable section

variable {n : ℕ}

theorem checkerboardXYTag_card_eq_half_cube :
    Fintype.card (CheckerboardXYTag n) = (2*n)^3/2 := by
  rw [checkerboardXYTag_card]
  have h : (2*n)^3 = 2*((2*n)*n*(2*n)) := by ring
  omega

theorem checkerboardXYTag_card_le_cube : Fintype.card (CheckerboardXYTag n) ≤ (2*n)^3 := by
  rw [checkerboardXYTag_card_eq_half_cube]
  exact Nat.div_le_self _ _

variable [NeZero (2*n)] {β : ℝ}

local notation "S" => spatialTorus3D (2*n)

/-- The marked family's private pivot is x-directed at every tag. -/
theorem checkerboardXYTag_first_direction (j : CheckerboardXYTag n) :
    ((S).p0 (checkerboardXYTag j)).2 = 0 := rfl

/-- The actual pivot list for the full checkerboard admits one native
simultaneous product refresh. -/
theorem checkerboardXYTag_pivotEdges_pairwise :
    (plaquettePivotEdges (checkerboardXYTag (n := n))).Pairwise
      (fun e f => Disjoint (incidentPlaqs e) (incidentPlaqs f)) :=
  plaquettePivotEdges_pairwise checkerboardXYTag
    (fun _ _ h => checkerboardXYTag_first_incident_disjoint h)

/-- Every fixed-x-direction incidence-disjoint family packs into the
same half-cube count that the periodic checkerboard attains. -/
theorem xDirectedPivots_card_le_checkerboard {ι : Type*} [Fintype ι]
    (e : ι → (spatialTorus3D (2*n)).Edge) (hx : ∀ i, (e i).2 = 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (incidentPlaqs (e i)) (incidentPlaqs (e j))) :
    Fintype.card ι ≤ Fintype.card (CheckerboardXYTag n) := by
  have hL : 2 ≤ 2*n := by have := NeZero.pos (2*n); omega
  rw [checkerboardXYTag_card_eq_half_cube]
  exact xDirectedPivots_card_le_half_cube hL e hx hdis

/-- The stationary rescaled checkerboard plaquettes control arbitrary
signed coefficients at every positive lag. -/
theorem rescaledCheckerboardPlaquette_doobDissip_ge
    (E : PrincipalEigenpair S β) (hβ : 1 ≤ β) (b : CheckerboardXYTag n → ℝ)
    (k : ℕ) (hk : 0 < k) :
    let f := ∑ j, b j • (β • centeredBarePlaquetteDefect E (checkerboardXYTag j))
    plaquetteRowDissipationFloor * (∑ j, b j^2) ≤ doobDissip E k f := by
  have hL : 2 ≤ 2*n := by have := NeZero.pos (2*n); omega
  exact rescaledPlaquetteFamily_doobDissip_ge E hβ hL checkerboardXYTag
    privateFirstLinks_checkerboardXYTag checkerboardXYTag_pivotEdges_pairwise b k hk

#print axioms checkerboardXYTag_card_eq_half_cube
#print axioms checkerboardXYTag_first_direction
#print axioms xDirectedPivots_card_le_checkerboard
#print axioms rescaledCheckerboardPlaquette_doobDissip_ge

end
end MathIR.YM.SU2WilsonCheckerboardPlaquetteDirichlet
