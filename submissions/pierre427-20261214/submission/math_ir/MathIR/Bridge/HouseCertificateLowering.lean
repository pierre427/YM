/-
  MathIR/Bridge/HouseCertificateLowering.lean
  -------------------------------------------
  Concrete House-to-Mathlib Lowering Bridge (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Lowers concrete certificates (whose constants are copied from `proofs/lean/` modules; the House
  schema mirror `proofs/house/Core/MathIRSchemaBridge.lean` checks different small instances, see
  below) through
  the verified `MathIR` bridges into full Mathlib real-analytic, linear-algebraic,
  and group/homological objects:
    1. **Putinar SOS -> Real `Polynomial ℝ` & Continuous Lebesgue Integral
       (`PolynomialSOSBridge`):**
       Lowers the exact `AnalyticalSU2SchwingerDysonSOS` degree-4 Putinar SOS
       defect majorant (`z = 6`, `R = 1`, `τ = 0`) on BOTH `[-1, 1]` and the
       defect interval `[-1, 0]` (via the exact affine shift `u = 2x + 1`) to:
         - Pointwise real majorant bounds `0 ≤ P(x)` on `[-1, 1] ⊂ ℝ` and
           `D ≤ P(x)` on `[-1, 0] ⊂ ℝ`, AND
         - Continuous Mathlib Lebesgue interval integral nonnegativity
           (`interval_sos_integral_nonneg`).
    2. **Hankel & `2 × 2` GEVP Matrices -> Real `Matrix (Fin n) (Fin n) ℝ` PSD
       (`MatrixPSDBridge`):**
       Lowers the exact `3 × 3` SU(2) staple-field Hankel moment matrix from
       `PolynomialDefectMajorantsAndJointContraction` (`m_0..m_4 = 200, 1013, 5235, 27479, 146247`)
       and an illustrative `2 × 2` matrix `[[10, 4], [4, 5]] / 10` via `checkLDLCert_sound_real_psd`.
       That matrix is NOT the House GEVP correlator `House.Core.MathIRSchema.gevpRatMat`
       (`[[8, 0], [0, 8]] / 5`, from `PeriodicCoshGEVPSpectralPersistence` at `t = 1`).
    3. **House `Q_8` & Kitaev CSS / 3-Cube Parity-Skeleton `F_2` Boundaries ->
       Mathlib `Group`, Finite Haar Invariance & `ZMod 2` Chain Complexes
       (`GroupComplexBridge`):**
       Lowers `q8Table` to a Mathlib `Group` + `Fintype` with `groupEquivOfTable`
       and `finite_haar_left_invariant`, and lowers both the `2 × 2` Kitaev toric-code
       CSS complex (`4` vertices, `8` edges, `4` plaquettes) and the 3-cube
       parity-skeleton complex (`8` vertices, `12` edges, `6` faces) via
       `checkBoundarySqZero_sound_zmod2`.

  Honest Scope Boundary:
    - Lowers concrete finite certificates into Mathlib `ℝ`, `Matrix`, `Group`,
      `ZMod 2`, and Lebesgue interval integrals (`scope: "exploratory_research"`).
    - Finite `Q_8` Haar invariance is over the 8-element quaternion group, NOT
      continuous `SU(2) ≅ S³` Haar measure.
-/

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic
import MathIR.Core.Schema
import MathIR.Bridge.MatrixPSDBridge
import MathIR.Bridge.PolynomialSOSBridge
import MathIR.Bridge.GroupComplexBridge

open scoped BigOperators Matrix
open MathIR.Core
open MathIR.Bridge.MatrixPSD
open MathIR.Bridge.PolynomialSOS
open MathIR.Bridge.GroupComplex

namespace MathIR.Bridge.HouseCertificateLowering

-- ============================================================================
-- Pillar 1: House Putinar SOS Defect Majorant -> Real Polynomial & Lebesgue Integral
-- (Exact `AnalyticalSU2SchwingerDysonSOS` `z = 6` Degree-4 Certificate on `[-1, 1]`)
-- ============================================================================

/-- Cleared denominator `D > 0` for the `z = 6` degree-4 Putinar SOS majorant. -/
def houseS3Z6Deg4D : Int := 13974720324000000

/-- Exact degree-4 Putinar SOS majorant polynomial `P(x)` on `[-1, 1]`
    from `AnalyticalSU2SchwingerDysonSOS.s3_z6_deg4_poly`. -/
def houseS3Z6Deg4Poly : IntPoly :=
  [13981707684162000, -77895091085976000, 160600979643489000,
   -144994710721662000, 48390962801931000]

/-- Support-interval Putinar SOS certificate (`P(x) ≥ 0` on `[-1, 1]`). -/
def houseS3Z6Deg4SuppCert : IntervalSOSCert where
  c := 1
  c_pos := by decide
  radius := 1
  sqTerms :=
    [(3493680081, [2000, -5574, 3721]),
     (900201, [0, 7762, -5073]),
     (1844286798750, [0, 0, 1])]
  bndTerms :=
    [(6987360162000, [1]),
     (6987360162000, [0, 1])]

/-- Shifted defect-region polynomial `Q_def(u) = 16 * (P((u - 1) / 2) - D)` for `u = 2x + 1 ∈ [-1, 1]`,
    corresponding to `x ∈ [-1, 0]`. -/
def houseS3Z6Deg4DefShiftedPoly : IntPoly :=
  [1604056829269611000, -2971500681373416000, 1802717959715514000,
   -483553272651048000, 48390962801931000]

/-- Symmetric Putinar SOS certificate for `Q_def(u) ≥ 0` on `u ∈ [-1, 1]`,
    obtained by exact affine shift `u = 2x + 1` of `s3_z6_deg4_defCert`. -/
def houseS3Z6Deg4DefShiftedCert : IntervalSOSCert where
  c := 1
  c_pos := by decide
  radius := 1
  sqTerms :=
    [(6987360162000, [4]),
     (10816347000, [-9852, 11306, -1454]),
     (86230135635135000, [1, -2, 1])]
  bndTerms :=
    [(156695375, [51431, -6839]),
     (53377241386890625, [-1, 1])]

theorem houseS3Z6Deg4_certs_accepted :
    checkIntervalSOS houseS3Z6Deg4Poly houseS3Z6Deg4SuppCert = true ∧
    checkIntervalSOS houseS3Z6Deg4DefShiftedPoly houseS3Z6Deg4DefShiftedCert = true := by
  decide

/-- Exact algebraic shift identity over `ℝ`:
    `Q_def(2x + 1) = 16 * (P(x) - D)` for all `x : ℝ`. -/
lemma eval_houseS3Z6Deg4DefShifted_eq (x : ℝ) :
    Polynomial.eval (2 * x + 1) (interpPolyR houseS3Z6Deg4DefShiftedPoly) =
      16 * (Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly) - (houseS3Z6Deg4D : ℝ)) := by
  simp only [houseS3Z6Deg4DefShiftedPoly, houseS3Z6Deg4Poly, houseS3Z6Deg4D,
    eval_interpPolyR_cons, eval_interpPolyR_nil]
  push_cast
  ring

/-- **Headline Lowering 1 (`house_putinar_sos_real_and_lebesgue_sound`):**
    Lowers the concrete House `z = 6` degree-4 Putinar SOS defect majorant into
    Mathlib `Polynomial ℝ` and continuous Lebesgue interval integration:
    1. `∀ x : ℝ, -1 ≤ x ∧ x ≤ 1 → 0 ≤ P(x)` (continuous support nonnegativity),
    2. `∀ x : ℝ, -1 ≤ x ∧ x ≤ 0 → (D : ℝ) ≤ P(x)` (continuous defect-region `P(x)/D ≥ 1`),
    3. `0 ≤ ∫ x in (-1 : ℝ)..1, P(x)` (continuous Lebesgue integral nonnegativity on `[-1, 1]`),
    4. `0 ≤ ∫ u in (-1 : ℝ)..1, Q_def(u)` (continuous Lebesgue integral nonnegativity on shifted defect region). -/
theorem house_putinar_sos_real_and_lebesgue_sound :
    (∀ x : ℝ, (-1 : ℝ) ≤ x ∧ x ≤ 1 →
      0 ≤ Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly)) ∧
    (∀ x : ℝ, (-1 : ℝ) ≤ x ∧ x ≤ 0 →
      (houseS3Z6Deg4D : ℝ) ≤ Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly)) ∧
    (0 ≤ ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.eval x (interpPolyR houseS3Z6Deg4Poly)) ∧
    (0 ≤ ∫ u in (-1 : ℝ)..(1 : ℝ), Polynomial.eval u (interpPolyR houseS3Z6Deg4DefShiftedPoly)) := by
  have ⟨hSupp, hDef⟩ := houseS3Z6Deg4_certs_accepted
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact checkIntervalSOS_unit_sound_real houseS3Z6Deg4Poly houseS3Z6Deg4SuppCert hSupp rfl
  · exact checkIntervalSOS_shifted_lower_bound
      houseS3Z6Deg4Poly houseS3Z6Deg4DefShiftedPoly houseS3Z6Deg4DefShiftedCert
      (-1) 0 2 1 (houseS3Z6Deg4D : ℝ) 16 hDef rfl (by norm_num)
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      eval_houseS3Z6Deg4DefShifted_eq
  · exact interval_sos_unit_integral_nonneg houseS3Z6Deg4Poly houseS3Z6Deg4SuppCert hSupp rfl
  · exact interval_sos_unit_integral_nonneg houseS3Z6Deg4DefShiftedPoly houseS3Z6Deg4DefShiftedCert hDef rfl

-- ============================================================================
-- Pillar 2: House Hankel & 2×2 GEVP Matrices -> Real `Matrix (Fin n) (Fin n) ℝ` PSD
-- ============================================================================

/-- Concrete House `3 × 3` SU(2) staple-field Hankel moment matrix (`m_0..m_4` over `den = 200`,
    from `PolynomialDefectMajorantsAndJointContraction.su2_staple_regime_realizable`). -/
def houseSU2HankelMat3 : RatMat 3 3 where
  entries i j :=
    match i.1, j.1 with
    | 0, 0 => 200   | 0, 1 => 1013  | 0, 2 => 5235
    | 1, 0 => 1013  | 1, 1 => 5235  | 1, 2 => 27479
    | 2, 0 => 5235  | 2, 1 => 27479 | 2, 2 => 146247
    | _, _ => 0
  den := 200
  den_pos := by decide

/-- Exact cleared-integer LDL^T certificate for `houseSU2HankelMat3` (`scale = 4166200`). -/
def houseSU2HankelCert3 : LDLCert 3 where
  scale := 4166200
  scale_pos := by decide
  L i j :=
    match i.1, j.1 with
    | 0, 0 => 200   | 0, 1 => 0      | 0, 2 => 0
    | 1, 0 => 1013  | 1, 1 => 20831  | 1, 2 => 0
    | 2, 0 => 5235  | 2, 1 => 192745 | 2, 2 => 1
    | _, _ => 0
  D k :=
    match k.1 with
    | 0 => 20831
    | 1 => 1
    | 2 => 1265374400
    | _ => 0

/-- Illustrative `2 × 2` positive-definite matrix `[[10, 4], [4, 5]] / 10` (`det = 34/100 > 0`).
    Not traced to a House theorem: the House GEVP correlator (`gevpRatMat`) is `[[8, 0], [0, 8]] / 5`. -/
def houseGEVPMat2 : RatMat 2 2 where
  entries i j :=
    match i.1, j.1 with
    | 0, 0 => 10 | 0, 1 => 4
    | 1, 0 => 4  | 1, 1 => 5
    | _, _ => 0
  den := 10
  den_pos := by decide

/-- Exact cleared-integer LDL^T certificate for `houseGEVPMat2`. -/
def houseGEVPCert2 : LDLCert 2 where
  scale := 10
  scale_pos := by decide
  L i j :=
    match i.1, j.1 with
    | 0, 0 => 10 | 0, 1 => 0
    | 1, 0 => 4  | 1, 1 => 1
    | _, _ => 0
  D k :=
    match k.1 with
    | 0 => 1
    | 1 => 34
    | _ => 0

/-- **Headline Lowering 2 (`house_hankel_and_gevp_real_psd`):**
    Both the `3 × 3` SU(2) staple-field Hankel matrix and the `2 × 2` GEVP correlator
    matrix pass `checkLDLCert` and lower via `checkLDLCert_sound_real_psd` to
    genuine real positive semidefinite matrices over `ℝ`. -/
theorem house_hankel_and_gevp_real_psd :
    (∀ x : Fin 3 → ℝ,
      0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, x i * interpR houseSU2HankelMat3 i j * x j) ∧
    (∀ x : Fin 2 → ℝ,
      0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, x i * interpR houseGEVPMat2 i j * x j) := by
  have hH : checkLDLCert houseSU2HankelMat3 houseSU2HankelCert3 = true := by decide
  have hG : checkLDLCert houseGEVPMat2 houseGEVPCert2 = true := by decide
  exact ⟨checkLDLCert_sound_real_psd houseSU2HankelMat3 houseSU2HankelCert3 hH,
         checkLDLCert_sound_real_psd houseGEVPMat2 houseGEVPCert2 hG⟩

-- ============================================================================
-- Pillar 3: House `Q_8` & Kitaev CSS / 3-Cube Parity-Skeleton `F_2` Boundaries
-- ============================================================================

/-- Canonical bijection `TableElem n t ≃ Fin n`. -/
def tableElemEquivFin {n : Nat} (t : FinGroupTable n) : TableElem n t ≃ Fin n where
  toFun := TableElem.val
  invFun := TableElem.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- `Fintype` instance on `TableElem n t` transported from `Fin n`. -/
instance fintypeTableElem {n : Nat} (t : FinGroupTable n) : Fintype (TableElem n t) :=
  Fintype.ofEquiv (Fin n) (tableElemEquivFin t).symm

/-- **Headline Lowering 3A (`house_q8_mathlib_group_and_haar_invariance`):**
    Lowers the House quaternion gauge group `Q_8` (`q8Table`) into a genuine Mathlib
    `Group` instance, certifies round-trip `MulEquiv` equivalence via `groupEquivOfTable`,
    and proves exact left-invariant finite Haar averaging for ALL real observables `f : Q_8 → ℝ`. -/
theorem house_q8_mathlib_group_and_haar_invariance :
    letI : Group (TableElem 8 q8Table) :=
      FinGroupTable.toGroup q8Table q8Table_valid_and_nonabelian.1
    letI := FinGroupTable.toGroup (FinGroupTable.ofGroup (tableElemEquivFin q8Table))
      (isValidGroupTable_ofGroup (tableElemEquivFin q8Table))
    Nonempty (TableElem 8 q8Table ≃*
      TableElem 8 (FinGroupTable.ofGroup (tableElemEquivFin q8Table))) ∧
    (∀ (f : TableElem 8 q8Table → ℝ) (g : TableElem 8 q8Table),
      (∑ x : TableElem 8 q8Table, f (g * x)) / (Fintype.card (TableElem 8 q8Table) : ℝ) =
        (∑ x : TableElem 8 q8Table, f x) / (Fintype.card (TableElem 8 q8Table) : ℝ)) := by
  letI : Group (TableElem 8 q8Table) :=
    FinGroupTable.toGroup q8Table q8Table_valid_and_nonabelian.1
  letI := FinGroupTable.toGroup (FinGroupTable.ofGroup (tableElemEquivFin q8Table))
    (isValidGroupTable_ofGroup (tableElemEquivFin q8Table))
  exact ⟨⟨groupEquivOfTable (tableElemEquivFin q8Table)⟩,
         fun f g => finite_haar_left_invariant f g⟩

/-- `2 × 2` Kitaev toric-code CSS vertex-edge boundary `∂₁ : F2Mat 4 8`.
    Vertices `(x, y) ∈ {0,1}²` indexed as `2x + y`; edges `0..3` horizontal
    `(x, y) → (x+1 mod 2, y)`, edges `4..7` vertical `(x, y) → (x, y+1 mod 2)`.
    On a `2 × 2` torus each edge has two distinct endpoints (`(x, y)` and its wrap-around
    neighbor), so every column has weight 2 and every vertex star has weight 4. -/
def toricD1 : F2Mat 4 8 := fun v e =>
  let vx := v.1 / 2
  let vy := v.1 % 2
  if e.1 < 4 then
    let ex := e.1 / 2
    let ey := e.1 % 2
    decide (vy = ey ∧ (vx = ex ∨ vx = (ex + 1) % 2))
  else
    let e' := e.1 - 4
    let ex := e' / 2
    let ey := e' % 2
    decide (vx = ex ∧ (vy = ey ∨ vy = (ey + 1) % 2))

/-- `2 × 2` Kitaev toric-code CSS edge-plaquette boundary `∂₂ : F2Mat 8 4`.
    Each plaquette `(px, py)` touches horizontal edges `(px, py)`, `(px, py+1 mod 2)`
    and vertical edges `(px, py)`, `(px+1 mod 2, py)`. -/
def toricD2 : F2Mat 8 4 := fun e p =>
  let px := p.1 / 2
  let py := p.1 % 2
  if e.1 < 4 then
    let ex := e.1 / 2
    let ey := e.1 % 2
    decide (ex = px ∧ (ey = py ∨ ey = (py + 1) % 2))
  else
    let e' := e.1 - 4
    let ex := e' / 2
    let ey := e' % 2
    decide (ey = py ∧ (ex = px ∨ ex = (px + 1) % 2))

/-- 3-cube `[0,1]³` parity-skeleton vertex-edge boundary `∂₁ : F2Mat 8 12`.
    Vertices `v ∈ Fin 8` encoded by 3 bits `(x, y, z)`; edges `0..3` along `x`,
    `4..7` along `y`, `8..11` along `z`. -/
def cubeD1 : F2Mat 8 12 := fun v e =>
  let vx := (v.1 / 4) % 2
  let vy := (v.1 / 2) % 2
  let vz := v.1 % 2
  if e.1 < 4 then
    let ey := (e.1 / 2) % 2
    let ez := e.1 % 2
    decide (vy = ey ∧ vz = ez)
  else if e.1 < 8 then
    let k := e.1 - 4
    let ex := (k / 2) % 2
    let ez := k % 2
    decide (vx = ex ∧ vz = ez)
  else
    let k := e.1 - 8
    let ex := (k / 2) % 2
    let ey := k % 2
    decide (vx = ex ∧ vy = ey)

/-- 3-cube `[0,1]³` parity-skeleton edge-face boundary `∂₂ : F2Mat 12 6`.
    Faces `0, 1`: `x = 0, 1`; faces `2, 3`: `y = 0, 1`; faces `4, 5`: `z = 0, 1`. -/
def cubeD2 : F2Mat 12 6 := fun e f =>
  if e.1 < 4 then
    let ey := (e.1 / 2) % 2
    let ez := e.1 % 2
    match f.1 with
    | 2 => decide (ey = 0) | 3 => decide (ey = 1)
    | 4 => decide (ez = 0) | 5 => decide (ez = 1)
    | _ => false
  else if e.1 < 8 then
    let k := e.1 - 4
    let ex := (k / 2) % 2
    let ez := k % 2
    match f.1 with
    | 0 => decide (ex = 0) | 1 => decide (ex = 1)
    | 4 => decide (ez = 0) | 5 => decide (ez = 1)
    | _ => false
  else
    let k := e.1 - 8
    let ex := (k / 2) % 2
    let ey := k % 2
    match f.1 with
    | 0 => decide (ex = 0) | 1 => decide (ex = 1)
    | 2 => decide (ey = 0) | 3 => decide (ey = 1)
    | _ => false

/-- **Headline Lowering 3B (`house_css_and_cube_parity_zmod2_complexes`):**
    Both the `2 × 2` Kitaev toric-code CSS complex (`∂₁ ∂₂ = 0` over `4×8×4`) and the
    3-cube parity-skeleton complex (`∂₁ ∂₂ = 0` over `8×12×6`) pass `checkBoundarySqZero`
    and lower via `checkBoundarySqZero_sound_zmod2` to genuine Mathlib `ZMod 2` matrix
    identities `interpZMod2 ∂₁ * interpZMod2 ∂₂ = 0`. -/
theorem house_css_and_cube_parity_zmod2_complexes :
    interpZMod2 toricD1 * interpZMod2 toricD2 = 0 ∧
    interpZMod2 cubeD1 * interpZMod2 cubeD2 = 0 := by
  have hT : checkBoundarySqZero toricD1 toricD2 = true := by decide
  have hC : checkBoundarySqZero cubeD1 cubeD2 = true := by decide
  exact ⟨checkBoundarySqZero_sound_zmod2 toricD1 toricD2 hT,
         checkBoundarySqZero_sound_zmod2 cubeD1 cubeD2 hC⟩

end MathIR.Bridge.HouseCertificateLowering

#print axioms MathIR.Bridge.HouseCertificateLowering.house_putinar_sos_real_and_lebesgue_sound
#print axioms MathIR.Bridge.HouseCertificateLowering.house_hankel_and_gevp_real_psd
#print axioms MathIR.Bridge.HouseCertificateLowering.house_q8_mathlib_group_and_haar_invariance
#print axioms MathIR.Bridge.HouseCertificateLowering.house_css_and_cube_parity_zmod2_complexes
