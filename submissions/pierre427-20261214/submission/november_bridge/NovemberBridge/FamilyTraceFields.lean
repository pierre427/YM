import YM.Extraction.LatticeFamily
import YM.Euclid.Lift

/-! Microscopic representatives and table readings on the Wilson family's own
register. All statements use the same table and require no phase selection. -/

set_option autoImplicit false
noncomputable section
namespace NovemberBridge
open YM YM.Table
variable {G : YM.Gauge} (C : YM.Family G) (S : YM.Table C.book)

/-- Split an affine insertion in a degree-indexed moment into two token readings
with the same spectators. In particular the second insertion can be the unit
with the negative vacuum expectation as coefficient. -/
theorem familyFrontAffine {n d : ℕ} (x : Points (n+1)) (v : Fin n → C.book.Token)
    (A B : C.book.Ref d) (z : ℂ) :
    S.read x (fun i => ⟨readDegrees (v := v) d i, vals v (A + z • B) i⟩) =
      S.read x (Fin.cons ⟨d,A⟩ v) + z * S.read x (Fin.cons ⟨d,B⟩ v) := by
  rw [S.read_eq x (readDegrees (v := v) d) (vals v (A + z • B)),
    S.front_eq v x A, S.front_eq v x B, update_front v A (A + z • B),
    head_add, head_scale, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
    ← update_front, ← update_front]
  rfl

/-- Recover the field class of the representative used for a native insertion. -/
theorem familyTokenClass (d : ℕ) (a : S.Field d) :
    S.classTokens ⟨d, S.representative d a⟩ = ⟨d,a⟩ := by
  change (⟨d, S.project d (S.representative d a)⟩ : S.Tag) = _
  rw [S.rep]

/-- All exterior responses can be computed before quotienting the field. -/
theorem familyFieldReplies (d : ℕ) (a : S.Field d) :
    S.spectra d a = S.replies d (S.representative d a) := by
  rw [← S.projected, S.rep]

end NovemberBridge
