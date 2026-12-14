import MathIR.YM.SU2VolumeUniformLocalDoobEscapeBridge

/-!
# Packing parallel pivots with disjoint Wilson plaquette incidence

An x-directed edge touches two xy plaquettes. Sending each pivot and
one choice of its two xy faces to a plaquette base point injects the
doubled family into the spatial torus. Native plaquette incidence,
rather than an assumed parity pattern, prevents overlap.
-/

set_option autoImplicit false

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs mem_incidentPlaqs_of_plaqEdge)

namespace MathIR.YM.SU2WilsonCheckerboardPlaquettePacking

variable {L : ℕ} [NeZero L]
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D L)
local notation "Site" => Fin L × Fin L × Fin L

/-- Bases of the two xy faces of a direction-zero edge. -/
private def xyFaceBase (e : Edge) : Bool → Site
  | false => e.1
  | true => (e.1.1, e.1.2.1 - 1, e.1.2.2)

private theorem xyFaceBase_mem (e : Edge) (hx : e.2 = 0) (b : Bool) :
    ((xyFaceBase e b, 0) : (spatialTorus3D L).Plaq) ∈ incidentPlaqs e := by
  rcases e with ⟨⟨x, y, z⟩, d⟩
  change d = (0 : Fin 3) at hx
  subst d
  cases b
  · exact mem_incidentPlaqs_of_plaqEdge (L := L) ((x, y, z), 0) 0
  · have h := mem_incidentPlaqs_of_plaqEdge (L := L) ((x, y - 1, z), 0) 2
    change ((x, y - 1, z), 0) ∈ incidentPlaqs ((x, y - 1 + 1, z), 0) at h
    rw [sub_add_cancel] at h
    exact h

private theorem xyFaceBase_injective (hL : 2 ≤ L) (e : Edge) :
    Function.Injective (xyFaceBase e) := by
  have hOne : (1 : Fin L) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 % L = 0 at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hShift : xyFaceBase e true ≠ xyFaceBase e false := by
    intro h
    have hy := congrArg (fun p : Site => p.2.1) h
    change e.1.2.1 - 1 = e.1.2.1 at hy
    exact hOne (sub_eq_self.mp hy)
  intro b c h
  cases b <;> cases c
  · rfl
  · exact (hShift h.symm).elim
  · exact (hShift h).elim
  · rfl

/-- An arbitrary finite family of direction-zero pivots with pairwise
disjoint native incidence consumes two xy plaquettes per pivot. This
gives twice the family size at most the spatial volume. -/
theorem xDirectedPivots_two_mul_card_le_cube {ι : Type*} [Fintype ι]
    (hL : 2 ≤ L) (e : ι → Edge) (hx : ∀ i, (e i).2 = 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (incidentPlaqs (e i)) (incidentPlaqs (e j))) :
    2 * Fintype.card ι ≤ L^3 := by
  let face (t : ι × Bool) : Site := xyFaceBase (e t.1) t.2
  have hface : Function.Injective face := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have he : i = j := by
      by_contra hij
      have hb := xyFaceBase_mem (e i) (hx i) b
      have hc := xyFaceBase_mem (e j) (hx j) c
      change xyFaceBase (e i) b = xyFaceBase (e j) c at h
      rw [← h] at hc
      exact (Finset.disjoint_left.mp (hdis i j hij)) hb hc
    subst j
    exact congrArg (Prod.mk i) (xyFaceBase_injective hL (e i) h)
  have hc := Fintype.card_le_of_injective face hface
  simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm 2,
    show L^3 = L * (L * L) by ring] using hc

/-- A disjoint-incidence parallel packing has at most half as many
pivots as the spatial volume, for any periodic side at least two. -/
theorem xDirectedPivots_card_le_half_cube {ι : Type*} [Fintype ι]
    (hL : 2 ≤ L) (e : ι → Edge) (hx : ∀ i, (e i).2 = 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (incidentPlaqs (e i)) (incidentPlaqs (e j))) :
    Fintype.card ι ≤ L^3 / 2 := by
  have h := xDirectedPivots_two_mul_card_le_cube hL e hx hdis
  omega

#print axioms xDirectedPivots_two_mul_card_le_cube
#print axioms xDirectedPivots_card_le_half_cube

end MathIR.YM.SU2WilsonCheckerboardPlaquettePacking
