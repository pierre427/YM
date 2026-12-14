import MathIR.YM.SU2JointPlaquetteHubFlow

/-!
# Checkerboard private plaquette links on the even Wilson torus

Mark the xy plaquette at every site whose transverse coordinates have
the same parity. Every spatial plaquette is incident to at most one
marked first link, including across the periodic seams.
-/

set_option autoImplicit false

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2JointPlaquetteHubFlow (PrivateFirstLinks)
open MathIR.YM.SU2LocalPlaquetteEndpointFlow (xyRowPlaquette)
open MathIR.YM.SU2VolumeUniformLocalDoobEscape (incidentPlaqs incidentPlaqsList)

namespace MathIR.YM.SU2WilsonCheckerboardPlaquetteGeometry

/-- For each longitudinal position and each transverse z, keep half
of the transverse y positions. -/
abbrev CheckerboardXYTag (n : ℕ) := Fin (2 * n) × Fin n × Fin (2 * n)

variable {n : ℕ}

/-- Select the member of a consecutive y pair whose parity matches z. -/
def checkerboardY (y : Fin n) (z : Fin (2 * n)) : Fin (2 * n) :=
  ⟨2 * y.val + z.val % 2, by have := y.isLt; omega⟩

theorem checkerboardXYTag_card : Fintype.card (CheckerboardXYTag n) = (2 * n) * n * (2 * n) := by
  simp [CheckerboardXYTag, Fintype.card_prod, Nat.mul_assoc]

local notation "Site" => Fin (2 * n) × Fin (2 * n) × Fin (2 * n)

private def tagSite (i : CheckerboardXYTag n) : Site :=
  (i.1, checkerboardY i.2.1 i.2.2, i.2.2)

private theorem tagSite_injective : Function.Injective (tagSite (n := n)) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have hx : x = x' := congrArg (fun p : Site => p.1) h
  have hz : z = z' := congrArg (fun p : Site => p.2.2) h
  have hy := congrArg (fun p : Site => p.2.1.val) h
  change 2 * y.val + z.val % 2 = 2 * y'.val + z'.val % 2 at hy
  rw [hz] at hy
  have hy' : y.val = y'.val := by omega
  exact Prod.ext hx (Prod.ext (Fin.ext hy') hz)

private theorem tagSite_parity (i : CheckerboardXYTag n) :
    (tagSite i).2.1.val % 2 = (tagSite i).2.2.val % 2 := by
  change (2 * i.2.1.val + i.2.2.val % 2) % 2 = i.2.2.val % 2
  omega

variable [NeZero (2 * n)]

local notation "Plaq" => SpatialSlice.Plaq (spatialTorus3D (2 * n))
local notation "Edge" => SpatialSlice.Edge (spatialTorus3D (2 * n))

/-- The native xy plaquette at the selected checkerboard site. -/
def checkerboardXYTag (i : CheckerboardXYTag n) : Plaq :=
  xyRowPlaquette (checkerboardY i.2.1 i.2.2) i.2.2 i.1

theorem checkerboardXYTag_injective : Function.Injective (checkerboardXYTag (n := n)) := by
  intro i j h
  exact tagSite_injective (congrArg (fun p : Plaq => p.1) h)

private theorem parity_succ_ne (u : Fin (2 * n)) : (u + 1).val % 2 ≠ u.val % 2 := by
  have hL : 1 < 2 * n := by have := NeZero.pos (2 * n); omega
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hL,
    Nat.mod_mod_of_dvd _ (show 2 ∣ 2 * n from ⟨n, rfl⟩)]
  omega

private theorem parity_prev_ne (u : Fin (2 * n)) : (u - 1).val % 2 ≠ u.val % 2 := by
  have h := parity_succ_ne (u - 1)
  rw [sub_add_cancel] at h
  exact fun he => h he.symm

theorem privateFirstLinks_checkerboardXYTag : PrivateFirstLinks (checkerboardXYTag (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j h
    exact tagSite_injective (congrArg (fun e : Edge => e.1) h)
  · intro i j h
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun e : Edge => e.2) h)
  · intro i j h
    have hy : (tagSite i).2.1 + 1 = (tagSite j).2.1 :=
      congrArg (fun e : Edge => e.1.2.1) h
    have hz : (tagSite i).2.2 = (tagSite j).2.2 :=
      congrArg (fun e : Edge => e.1.2.2) h
    apply parity_succ_ne (tagSite i).2.1
    rw [hy, tagSite_parity j, ← hz, tagSite_parity i]
  · intro i j h
    exact (by decide : (1 : Fin 3) ≠ 0) (congrArg (fun e : Edge => e.2) h)

/-- Of the two x links incident to a plaquette in the xy or zx plane,
only one has a base of matching transverse parity. -/
private def decodeIncidentSite (p : Plaq) : Site :=
  if p.1.2.1.val % 2 = p.1.2.2.val % 2 then p.1
  else if p.2 = 0 then (p.1.1, p.1.2.1 + 1, p.1.2.2)
  else (p.1.1, p.1.2.1, p.1.2.2 + 1)

private theorem decode_incident_first_edge (i : CheckerboardXYTag n) (p : Plaq)
    (hp : p ∈ incidentPlaqs ((spatialTorus3D (2 * n)).p0 (checkerboardXYTag i))) :
    decodeIncidentSite p = tagSite i := by
  let x := (tagSite i).1
  let y := (tagSite i).2.1
  let z := (tagSite i).2.2
  have hParity : y.val % 2 = z.val % 2 := tagSite_parity i
  have hY : (y - 1).val % 2 ≠ z.val % 2 := by
    rw [← hParity]
    exact parity_prev_ne y
  have hZ : y.val % 2 ≠ (z - 1).val % 2 := by
    rw [hParity]
    exact fun h => parity_prev_ne z h.symm
  change p ∈ incidentPlaqs ((x, y, z), (0 : Fin 3)) at hp
  change decodeIncidentSite p = (x, y, z)
  simp only [incidentPlaqs, List.mem_toFinset, incidentPlaqsList, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · simp only [decodeIncidentSite, if_pos hParity]
  · simp [decodeIncidentSite, hY]
  · simp only [decodeIncidentSite, if_pos hParity]
  · simp [decodeIncidentSite, hZ]

/-- Distinct marked first links have disjoint native plaquette incidence. -/
theorem checkerboardXYTag_first_incident_disjoint :
    Pairwise (fun i j : CheckerboardXYTag n =>
      Disjoint (incidentPlaqs ((spatialTorus3D (2 * n)).p0 (checkerboardXYTag i)))
        (incidentPlaqs ((spatialTorus3D (2 * n)).p0 (checkerboardXYTag j)))) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun p hi hj => hij ?_
  exact tagSite_injective
    ((decode_incident_first_edge i p hi).symm.trans (decode_incident_first_edge j p hj))

#print axioms checkerboardXYTag_injective
#print axioms checkerboardXYTag_card
#print axioms privateFirstLinks_checkerboardXYTag
#print axioms checkerboardXYTag_first_incident_disjoint

end MathIR.YM.SU2WilsonCheckerboardPlaquetteGeometry
