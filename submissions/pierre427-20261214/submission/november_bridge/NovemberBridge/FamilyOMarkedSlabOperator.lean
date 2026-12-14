import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import NovemberBridge.FamilyOFieldDictionary

/-!
# Bounded Marked-Slab Operator for Pinned November Grade-4 `Family.O`

This module constructs the bounded marked-slab integral kernel and continuous linear operator
between the enclosing spatial boundary slices of a seam-disjoint time window `[a, a + m]` for
pinned November `YM.Family.O` tokens (specialized to the concrete grade-4 magnetic
curvature-squared token `magCurvSqLabel = F_{01}^2` from `NovemberBridge.FamilyOFieldDictionary`),
preserving the literal mesh factor `((C.S.a N : ℂ) ^ d)⁻¹ = ((C.S.denominator N).val : ℂ) ^ d`,
boundary gauge invariance, and the exact oriented Osterwalder–Schrader (OS) adjoint relation.

## Main Proved Results
1. **Section 1 — Spatial Slice & Seam-Disjoint Slab Assembly:**
   - `SpatialSliceConfig G l` with normalized product Haar probability measure `spatialPrior G l`
     and `SlabInteriorConfig G l m` with normalized product Haar probability measure
     `slabInteriorPrior G l m` (interior spatial slices `1 ≤ k < m` and interior temporal links
     `0 ≤ k < m`, disjoint from the periodic seam `(l - 1) → 0`).
   - `SeamDisjointWindow l a m` (`1 ≤ a ∧ 1 ≤ m ∧ a + m < l.val`): ensures both `[a, a + m]`
     and its Euclidean time-reflection `[l - (a + m), l - a]` stay strictly inside `[1, l - 1]`.
   - `familyO_on_assembleSlab_eq`: whenever `[a, a + m]` encloses `timeSlab o R_d`, `C.O N p v o`
     evaluated on `assembleSlab` agrees literally with `C.O N p v o U` on every full torus
     configuration `U` (zero exterior or seam dependence).
2. **Section 2 — Exact Slab Wilson Weight, Energy Factorization, Gauge & Reflection Symmetries:**
   - `slabEnergy`, `slabWeight`, `exteriorEnergy`, `exteriorWeight`: exact split
     `YM.Wilson.energy U = slabEnergy l a m U + exteriorEnergy l a m U` and
     `YM.Wilson.bare β U = slabWeight l a m β U * exteriorWeight l a m β U`.
   - `slabEnergy_on_assembleSlab_eq`: `slabEnergy` depends only on the slab links in `[a, a + m]`.
   - `slabEnergy_gauge`: exact full-torus gauge invariance of `slabEnergy`.
   - `slabEnergy_timeMirror_eq`: exact reflection identity
     `slabEnergy l (l.val - (a + m)) m U = slabEnergy l a m (pull (Signed.mirror timeAxis) 0 U)`.
3. **Section 3 — Bounded Marked-Slab Kernel, Literal Mesh Factor, & `L²` Operator:**
   - `markedSlabKernel` and `unmarkedSlabKernel`: integrating out `SlabInteriorConfig` against
     `slabInteriorPrior`.
   - `markedSlabKernel_eq_mesh_mul_bare`: exact literal extraction of `((C.S.denominator N).val : ℂ) ^ d`.
   - `markedSlabKernel_norm_le_unmarked`: pointwise bound by `M_bare * (denominator N)^d * K_0`.
   - `markedSlabKernel_gaugeInvariant`: exact invariance under independent boundary gauge
     transformations `(g_minus, g_plus)` on the enclosing slices `a` and `a + m`.
   - `markedSlabOp`: genuine bounded linear operator
     `Lp ℂ 2 (spatialPrior G (C.side N p)) →L[ℂ] Lp ℂ 2 (spatialPrior G (C.side N p))`
     with explicit operator-norm bound `markedSlabOp_norm_le`, plus concrete grade-4
     specialization `grade4MagCurvSqSlabOp` for `bareMagCurvSqCoeff C N p`.
4. **Section 4 — Exact Oriented OS-Adjoint Relation:**
   - `markedSlabKernel_os_adjoint`:
     `markedSlabKernel ... (C.book.adj d timeAxis v) (timeMirror o) (l - (a + m)) m U_+ U_- = star (markedSlabKernel ... v o a m U_- U_+)`.
   - `integralOp_inner_adjoint` (generic kernel adjoint) & `markedSlabOp_adjoint_eq`:
     `ContinuousLinearMap.adjoint (markedSlabOp ... v o a m) = markedSlabOp ... (C.book.adj d timeAxis v) (timeMirror o) (l - (a + m)) m`.

## Honest Scope & Coordination Notes
- Keeps `agy-ym-canonical-chain`'s single-slice integrated Polyakov-seam transfer theorem
  strictly separate while sharing the `WilsonLawCorrespondence` and `FamilyOFieldDictionary`
  conventions (`YM.timeAxis = 3`, `timeMirror`, `timeMirrorLinks`).
- The declared `SectionData.footprint` is a sufficient locality envelope for `Family.O`; it
  does not by itself rule out alternate single-slice factorizations.
- Establishes finite-volume operator construction and exact symmetries only
  (`scope: "exploratory_research"`).
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter
open scoped BigOperators Topology ComplexConjugate InnerProductSpace ENNReal

-- ============================================================================
-- Section 1: Spatial Slice Space, Seam-Disjoint Window & Slab Assembly
-- ============================================================================

section SlabGeometry

/-- Spatial coordinates on the 3D slice perpendicular to `YM.timeAxis = 3`. -/
abbrev SpatialSite (l : YM.Lattice.Side) := YM.SpaceAxis → YM.Lattice.Per l

/-- Combine a 3D spatial site and a periodic time coordinate into a 4D torus site. -/
def mkSite {l : YM.Lattice.Side} (x : SpatialSite l) (t : YM.Lattice.Per l) : YM.Lattice.Site l :=
  fun μ =>
    if h : μ.val < 3 then x ⟨μ.val, h⟩ else t

@[simp] theorem mkSite_timeAxis {l : YM.Lattice.Side} (x : SpatialSite l) (t : YM.Lattice.Per l) :
    mkSite x t YM.timeAxis = t := by
  simp [mkSite, YM.timeAxis]

@[simp] theorem mkSite_castSucc {l : YM.Lattice.Side} (x : SpatialSite l) (t : YM.Lattice.Per l)
    (i : YM.SpaceAxis) :
    mkSite x t i.castSucc = x i := by
  simp [mkSite, i.isLt]

/-- Project a 4D torus site to its 3D spatial coordinates. -/
def spatialProj {l : YM.Lattice.Side} (x : YM.Lattice.Site l) : SpatialSite l :=
  fun i => x i.castSucc

@[simp] theorem spatialProj_mkSite {l : YM.Lattice.Side} (x : SpatialSite l) (t : YM.Lattice.Per l) :
    spatialProj (mkSite x t) = x := by
  funext i; simp [spatialProj]

@[simp] theorem mkSite_spatialProj {l : YM.Lattice.Side} (x : YM.Lattice.Site l) :
    mkSite (spatialProj x) (x YM.timeAxis) = x := by
  funext μ
  by_cases h : μ.val < 3
  · simp only [mkSite, h, ↓reduceDIte, spatialProj]
    exact congrArg x (Fin.ext rfl)
  · have h3 : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
    subst h3
    simp [mkSite, YM.timeAxis]

/-- Gauge link configurations on a single 3D constant-time spatial slice. -/
abbrev SpatialSliceConfig (G : YM.Gauge) (l : YM.Lattice.Side) :=
  (SpatialSite l × YM.SpaceAxis) → G.El

/-- Normalized product Haar probability measure on a single 3D spatial slice. -/
def spatialPrior (G : YM.Gauge) (l : YM.Lattice.Side) : Measure (SpatialSliceConfig G l) :=
  Measure.pi fun _ => G.probHaar

instance instIsProbabilityMeasureSpatialPrior (G : YM.Gauge) (l : YM.Lattice.Side) :
    IsProbabilityMeasure (spatialPrior G l) := by
  unfold spatialPrior; infer_instance

/-- Interior link configurations of a slab of `m` time steps (`m + 1` slices total, with
`m - 1` interior spatial slices and `m` layers of interior temporal links). -/
abbrev SlabInteriorConfig (G : YM.Gauge) (l : YM.Lattice.Side) (m : ℕ) :=
  (Fin (m - 1) → SpatialSliceConfig G l) × (Fin m → SpatialSite l → G.El)

/-- Normalized product Haar probability measure on the interior links of an `m`-step slab. -/
def slabInteriorPrior (G : YM.Gauge) (l : YM.Lattice.Side) (m : ℕ) :
    Measure (SlabInteriorConfig G l m) :=
  (Measure.pi fun _ : Fin (m - 1) => spatialPrior G l).prod
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar)

instance instIsProbabilityMeasureSlabInteriorPrior (G : YM.Gauge) (l : YM.Lattice.Side) (m : ℕ) :
    IsProbabilityMeasure (slabInteriorPrior G l m) := by
  unfold slabInteriorPrior; infer_instance

/-- A closed time window `[a, a + m]` on a torus of side `l` is **seam-disjoint** (for both
itself and its Euclidean time-reflection `[l - (a + m), l - a]`) when `1 ≤ a`, `1 ≤ m`, and
`a + m < l.val`. Neither window touches time `0` nor crosses the periodic seam `(l - 1) → 0`. -/
structure SeamDisjointWindow (l : YM.Lattice.Side) (a m : ℕ) : Prop where
  a_pos : 1 ≤ a
  m_pos : 1 ≤ m
  hi_lt : a + m < l.val

/-- The reflected window `[l - (a + m), l - a]` of a seam-disjoint window is also seam-disjoint. -/
theorem SeamDisjointWindow.reflected {l : YM.Lattice.Side} {a m : ℕ}
    (hw : SeamDisjointWindow l a m) :
    SeamDisjointWindow l (l.val - (a + m)) m where
  a_pos := by have := hw.hi_lt; omega
  m_pos := hw.m_pos
  hi_lt := by have := hw.a_pos; have := hw.hi_lt; omega

/-- A window `[a, a + m]` encloses the symmetric time slab of radius `R` around anchor `o`. -/
structure WindowEnclosesSlab (l : YM.Lattice.Side) (a m : ℕ) (o : YM.Lattice.Site l) (R : ℕ) :
    Prop where
  lo_le : a + R ≤ (o YM.timeAxis).val
  hi_le : (o YM.timeAxis).val + R ≤ a + m

private lemma zmod_val_neg_of_ne_zero {n : ℕ} [NeZero n] (x : ZMod n) (hx : x ≠ 0) :
    (-x).val = n - x.val := by
  have hlt : x.val < n := ZMod.val_lt x
  have hpos : 0 < x.val := by
    by_contra h0
    exact hx ((ZMod.val_eq_zero x).mp (by omega))
  have hcast : ((n - x.val : ℕ) : ZMod n) = -x := by
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

/-- Reflected window encloses the reflected anchor `YangMills.Wilson.timeMirror o`. -/
theorem WindowEnclosesSlab.reflected {l : YM.Lattice.Side} {a m : ℕ}
    {o : YM.Lattice.Site l} {R : ℕ}
    (hw : SeamDisjointWindow l a m) (he : WindowEnclosesSlab l a m o R) :
    WindowEnclosesSlab l (l.val - (a + m)) m (YangMills.Wilson.timeMirror o) R := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hlt : (o YM.timeAxis).val < l.val := ZMod.val_lt _
  have hpos : 0 < (o YM.timeAxis).val := by have := hw.a_pos; have := he.lo_le; omega
  have hne : o YM.timeAxis ≠ 0 := by
    intro h0
    have : (o YM.timeAxis).val = 0 := by rw [h0, ZMod.val_zero]
    omega
  have hval_mirror : (YangMills.Wilson.timeMirror o YM.timeAxis).val =
      l.val - (o YM.timeAxis).val := by
    simp only [YangMills.Wilson.timeMirror, ↓reduceIte]
    exact zmod_val_neg_of_ne_zero (o YM.timeAxis) hne
  refine ⟨?_, ?_⟩
  · rw [hval_mirror]; have := hw.hi_lt; have := he.hi_le; omega
  · rw [hval_mirror]; have := hw.a_pos; have := hw.hi_lt; have := he.lo_le; omega

/-- Extract the spatial slice configuration at integer time coordinate `t` from a full 4D
torus configuration `U`. -/
def extractSlice {G : YM.Gauge} (l : YM.Lattice.Side) (t : ℕ)
    (U : YM.Wilson.Config G l) : SpatialSliceConfig G l :=
  fun ⟨x, i⟩ => U (mkSite x (t : YM.Lattice.Per l), i.castSucc)

/-- Extract the interior link configuration of window `[a, a + m]` from a full 4D torus
configuration `U`. -/
def extractInterior {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (U : YM.Wilson.Config G l) : SlabInteriorConfig G l m :=
  (fun k => extractSlice l (a + 1 + k.val) U,
   fun k x => U (mkSite x ((a + k.val : ℕ) : YM.Lattice.Per l), YM.timeAxis))

/-- Assemble a full 4D torus configuration from the two enclosing spatial boundary slices
`U_minus` (at time `a`) and `U_plus` (at time `a + m`), together with the interior slab links
`W` on `[a, a + m]`, padding all links outside `[a, a + m]` with `1 : G.El`. -/
def assembleSlab {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (U_minus U_plus : SpatialSliceConfig G l) (W : SlabInteriorConfig G l m) :
    YM.Wilson.Config G l :=
  fun ⟨x, μ⟩ =>
    let t := (x YM.timeAxis).val
    if hμ : μ.val < 3 then
      let i : YM.SpaceAxis := ⟨μ.val, hμ⟩
      if t = a then U_minus (spatialProj x, i)
      else if t = a + m then U_plus (spatialProj x, i)
      else if hmid : a < t ∧ t < a + m then
        W.1 ⟨t - (a + 1), by omega⟩ (spatialProj x, i)
      else 1
    else
      if htm : a ≤ t ∧ t < a + m then
        W.2 ⟨t - a, by omega⟩ (spatialProj x)
      else 1

/-- Continuity of `assembleSlab` in `(U_minus, U_plus, W)`. -/
theorem continuous_assembleSlab {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) :
    Continuous (fun p : SpatialSliceConfig G l × SpatialSliceConfig G l × SlabInteriorConfig G l m =>
      assembleSlab l a m p.1 p.2.1 p.2.2) := by
  apply continuous_pi
  rintro ⟨x, μ⟩
  unfold assembleSlab
  dsimp only
  split_ifs <;> fun_prop

/-- On every edge with both endpoints inside `[a, a + m]` (in `.val`), `assembleSlab` recovers
the original full-torus configuration `U` literally. -/
theorem assembleSlab_extract_eq_on_window {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (hw : SeamDisjointWindow l a m) (U : YM.Wilson.Config G l)
    (e : YM.Lattice.Edge (YM.Lattice.Site l))
    (h1 : a ≤ (e.1 YM.timeAxis).val ∧ (e.1 YM.timeAxis).val ≤ a + m)
    (h2 : a ≤ ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ∧
      ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m) :
    assembleSlab l a m (extractSlice l a U) (extractSlice l (a + m) U)
      (extractInterior l a m U) e = U e := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rcases e with ⟨x, μ⟩
  dsimp only at h1 h2 ⊢
  have hcast (k : ℕ) (hk : k = (x YM.timeAxis).val) :
      ((k : ℕ) : YM.Lattice.Per l) = x YM.timeAxis := by
    rw [hk, ZMod.natCast_zmod_val]
  unfold assembleSlab
  dsimp only
  by_cases hμ : μ.val < 3
  · rw [dif_pos hμ]
    have hμ_eq : (⟨μ.val, hμ⟩ : YM.SpaceAxis).castSucc = μ := Fin.ext rfl
    by_cases hta : (x YM.timeAxis).val = a
    · rw [if_pos hta]
      simp only [extractSlice, hμ_eq, hcast a hta.symm, mkSite_spatialProj]
    · rw [if_neg hta]
      by_cases htb : (x YM.timeAxis).val = a + m
      · rw [if_pos htb]
        simp only [extractSlice, hμ_eq, hcast (a + m) htb.symm, mkSite_spatialProj]
      · rw [if_neg htb]
        have hmid : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := by omega
        rw [dif_pos hmid]
        have hk : a + 1 + ((x YM.timeAxis).val - (a + 1)) = (x YM.timeAxis).val := by omega
        simp only [extractInterior, extractSlice, hμ_eq, hk, ZMod.natCast_zmod_val,
          mkSite_spatialProj]
  · rw [dif_neg hμ]
    have hμ_t : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
    subst hμ_t
    have hlt_b : (x YM.timeAxis).val < a + m := by
      by_contra hge
      have htb : (x YM.timeAxis).val = a + m := by omega
      have hstep : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by
        simp [YM.Lattice.step_apply]
      have hval_next :
          ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
            a + m + 1 := by
        have hlt1 : a + m + 1 < l.val ∨ a + m + 1 = l.val := by have := hw.hi_lt; omega
        rw [hstep]
        haveI : Fact (1 < l.val) := ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
        rw [ZMod.val_add, ZMod.val_one l.val, htb]
        rcases hlt1 with hlt1 | heq1
        · exact Nat.mod_eq_of_lt hlt1
        · exfalso
          have h0 : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val = 0 := by
            rw [hstep, ZMod.val_add, ZMod.val_one l.val, htb, heq1, Nat.mod_self]
          have := hw.a_pos; omega
      omega
    have htm : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := ⟨h1.1, hlt_b⟩
    rw [dif_pos htm]
    have hk : a + ((x YM.timeAxis).val - a) = (x YM.timeAxis).val := by omega
    simp only [extractInterior, hk, ZMod.natCast_zmod_val, mkSite_spatialProj]

/-- Every site in `timeSlab o R` has its `.val` time coordinate inside `[a, a + m]` whenever
`[a, a + m]` is seam-disjoint and encloses `timeSlab o R`. -/
theorem timeSlab_mem_window {l : YM.Lattice.Side} {a m R : ℕ} {o z : YM.Lattice.Site l}
    (hw : SeamDisjointWindow l a m) (he : WindowEnclosesSlab l a m o R)
    (hz : z ∈ timeSlab o R) :
    a ≤ (z YM.timeAxis).val ∧ (z YM.timeAxis).val ≤ a + m := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hdiff : (YM.Lattice.lift (z - o) YM.timeAxis).natAbs ≤ R := hz
  set d : ℤ := YM.Lattice.lift (z - o) YM.timeAxis
  have hd_le : - (R : ℤ) ≤ d ∧ d ≤ (R : ℤ) := by
    have : d.natAbs ≤ R := hdiff
    omega
  have hcast : ((d : ℤ) : YM.Lattice.Per l) = z YM.timeAxis - o YM.timeAxis := by
    have hw := YM.Lattice.wrap_lift (z - o)
    exact congrFun hw YM.timeAxis
  have hsum : z YM.timeAxis = (((((o YM.timeAxis).val : ℤ) + d).toNat : ℕ) : YM.Lattice.Per l) := by
    have hnn : 0 ≤ ((o YM.timeAxis).val : ℤ) + d := by
      have := hw.a_pos; have := he.lo_le; omega
    have h1 : ((((o YM.timeAxis).val : ℤ) + d).toNat : ℤ) = ((o YM.timeAxis).val : ℤ) + d :=
      Int.toNat_of_nonneg hnn
    have h2 : (((((o YM.timeAxis).val : ℤ) + d).toNat : ℕ) : YM.Lattice.Per l) =
        o YM.timeAxis + ((d : ℤ) : YM.Lattice.Per l) := by
      rw [← Int.cast_natCast, h1, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [h2, hcast, add_sub_cancel]
  have hlt : (((o YM.timeAxis).val : ℤ) + d).toNat < l.val := by
    have := hw.hi_lt; have := he.hi_le; omega
  have hval : (z YM.timeAxis).val = (((o YM.timeAxis).val : ℤ) + d).toNat := by
    rw [hsum, ZMod.val_natCast_of_lt hlt]
  rw [hval]
  have := he.lo_le; have := he.hi_le; omega

/-- **Exact Slab Locality Identity for `Family.O`:** Whenever `[a, a + m]` is a seam-disjoint
window enclosing `timeSlab o R_d` (`C.ref d ≤ N`), `C.O N p v o` evaluated on `assembleSlab`
agrees literally with `C.O N p v o U` on every full torus configuration `U`. -/
theorem familyO_on_assembleSlab_eq {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d) (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    (U : YM.Wilson.Config G (C.side N p)) :
    C.O N p v o
        (assembleSlab (C.side N p) a m
          (extractSlice (C.side N p) a U)
          (extractSlice (C.side N p) (a + m) U)
          (extractInterior (C.side N p) a m U)) =
      C.O N p v o U := by
  apply familyO_localOn_timeSlab C hC hfit v o
  intro e he1 he2
  exact assembleSlab_extract_eq_on_window (C.side N p) a m hw U e
    (timeSlab_mem_window hw he he1) (timeSlab_mem_window hw he he2)

end SlabGeometry

-- ============================================================================
-- Section 2: Exact Slab Wilson Weight, Energy Split, Gauge & Reflection Symmetry
-- ============================================================================

section SlabBoltzmann

/-- Plaquette weight for the closed slab window `[a, a + m]`:
- Spatial plaquettes (`p.2.val.2 ≠ YM.timeAxis`): `1/2` on the two enclosing boundary slices
  `a` and `a + m`, `1` on interior slices `a < t < a + m`, `0` outside.
- Temporal plaquettes (`p.2.val.2 = YM.timeAxis`): `1` for `a ≤ t < a + m`, `0` outside. -/
def slabPlaqWeight (l : YM.Lattice.Side) (a m : ℕ)
    (p : YM.Lattice.Face (YM.Lattice.Per l)) : ℝ :=
  let t := (p.1 YM.timeAxis).val
  if p.2.val.2 = YM.timeAxis then
    if a ≤ t ∧ t < a + m then 1 else 0
  else
    if t = a ∨ t = a + m then (1 / 2 : ℝ)
    else if a < t ∧ t < a + m then 1
    else 0

theorem slabPlaqWeight_nonneg (l : YM.Lattice.Side) (a m : ℕ)
    (p : YM.Lattice.Face (YM.Lattice.Per l)) :
    0 ≤ slabPlaqWeight l a m p := by
  unfold slabPlaqWeight
  dsimp only
  split_ifs <;> norm_num

theorem slabPlaqWeight_le_one (l : YM.Lattice.Side) (a m : ℕ)
    (p : YM.Lattice.Face (YM.Lattice.Per l)) :
    slabPlaqWeight l a m p ≤ 1 := by
  unfold slabPlaqWeight
  dsimp only
  split_ifs <;> norm_num

/-- Exact Wilson energy restricted to the enclosing slab `[a, a + m]` (with half-weight on
the two enclosing boundary spatial slices `a` and `a + m`). -/
def slabEnergy {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (U : YM.Wilson.Config G l) : ℝ :=
  ∑ p : YM.Lattice.Face (YM.Lattice.Per l),
    slabPlaqWeight l a m p * G.price (YM.Lattice.faceValue U p)

/-- Complementary exterior Wilson energy (`1 - slabPlaqWeight` per plaquette). -/
def exteriorEnergy {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (U : YM.Wilson.Config G l) : ℝ :=
  ∑ p : YM.Lattice.Face (YM.Lattice.Per l),
    (1 - slabPlaqWeight l a m p) * G.price (YM.Lattice.faceValue U p)

/-- Exact full-torus Wilson energy split into slab + exterior parts. -/
theorem energy_eq_slabEnergy_add_exteriorEnergy {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (U : YM.Wilson.Config G l) :
    YM.Wilson.energy U = slabEnergy l a m U + exteriorEnergy l a m U := by
  unfold YM.Wilson.energy slabEnergy exteriorEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Exact slab Boltzmann weight `exp(-β * slabEnergy l a m U)`. -/
def slabWeight {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (U : YM.Wilson.Config G l) : ℝ :=
  Real.exp (-β * slabEnergy l a m U)

/-- Complementary exterior Boltzmann weight `exp(-β * exteriorEnergy l a m U)`. -/
def exteriorWeight {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (U : YM.Wilson.Config G l) : ℝ :=
  Real.exp (-β * exteriorEnergy l a m U)

/-- Exact factorization of the full-torus Wilson Boltzmann weight `YM.Wilson.bare β U`. -/
theorem bare_eq_slabWeight_mul_exteriorWeight {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (β : ℝ) (U : YM.Wilson.Config G l) :
    YM.Wilson.bare β U = slabWeight l a m β U * exteriorWeight l a m β U := by
  unfold YM.Wilson.bare slabWeight exteriorWeight
  rw [← Real.exp_add, ← mul_add, ← energy_eq_slabEnergy_add_exteriorEnergy]

theorem slabEnergy_nonneg {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (U : YM.Wilson.Config G l) :
    0 ≤ slabEnergy l a m U :=
  Finset.sum_nonneg fun p _ =>
    mul_nonneg (slabPlaqWeight_nonneg l a m p) (G.price_range _).1

theorem slabWeight_pos {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (U : YM.Wilson.Config G l) :
    0 < slabWeight l a m β U :=
  Real.exp_pos _

theorem continuous_slabEnergy {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) :
    Continuous (slabEnergy (G := G) l a m) := by
  unfold slabEnergy YM.Lattice.faceValue
  apply continuous_finsetSum
  intro p _
  exact continuous_const.mul (G.continuous_price.comp (YM.Wilson.continuous_travel _ _))

theorem continuous_slabWeight {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ) :
    Continuous (slabWeight (G := G) l a m β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_slabEnergy l a m))

/-- `slabEnergy` is invariant under every full-torus gauge transformation `g : Site l → G.El`. -/
theorem slabEnergy_gauge {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (g : YM.Lattice.Site l → G.El) (U : YM.Wilson.Config G l) :
    slabEnergy l a m (YM.Lattice.gauge g U) = slabEnergy l a m U := by
  unfold slabEnergy
  apply Finset.sum_congr rfl
  intro p _
  rw [YM.Lattice.face_gauge, G.price_conj]

theorem slabWeight_gauge {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (g : YM.Lattice.Site l → G.El) (U : YM.Wilson.Config G l) :
    slabWeight l a m β (YM.Lattice.gauge g U) = slabWeight l a m β U := by
  unfold slabWeight; rw [slabEnergy_gauge]

/-- Every plaquette with nonzero `slabPlaqWeight` uses only edges inside `[a, a + m]`, so
`slabEnergy` on `assembleSlab` agrees literally with `slabEnergy` on `U`. -/
theorem slabEnergy_on_assembleSlab_eq {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (hw : SeamDisjointWindow l a m) (U : YM.Wilson.Config G l) :
    slabEnergy l a m
        (assembleSlab l a m (extractSlice l a U) (extractSlice l (a + m) U)
          (extractInterior l a m U)) =
      slabEnergy l a m U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  haveI : Fact (1 < l.val) := ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
  unfold slabEnergy
  apply Finset.sum_congr rfl
  intro p _
  by_cases hw0 : slabPlaqWeight l a m p = 0
  · simp [hw0]
  · congr 2
    rcases p with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
    change i < j at hij
    have hi3 : i ≠ YM.timeAxis := by
      intro h; subst h
      have hjlt : j.val < 4 := j.isLt
      have hilt : YM.timeAxis.val < j.val := hij
      have h3 : YM.timeAxis.val = 3 := rfl
      omega
    have hstep_sp (y : YM.Lattice.Site l) (k : YM.Axis) (hk : k ≠ YM.timeAxis) :
        (y + (YM.Lattice.step k : YM.Lattice.Site l)) YM.timeAxis = y YM.timeAxis := by
      simp [YM.Lattice.step_apply, Ne.symm hk]
    have hrange : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val ≤ a + m := by
      unfold slabPlaqWeight at hw0
      dsimp only at hw0
      by_cases hj : j = YM.timeAxis
      · simp only [hj, ↓reduceIte] at hw0
        by_cases h1 : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
        · omega
        · rw [if_neg h1] at hw0; exact absurd rfl hw0
      · simp only [hj, ↓reduceIte] at hw0
        by_cases h1 : (x YM.timeAxis).val = a ∨ (x YM.timeAxis).val = a + m
        · omega
        · rw [if_neg h1] at hw0
          by_cases h2 : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
          · omega
          · rw [if_neg h2] at hw0; exact absurd rfl hw0
    have hface_eq (V : YM.Wilson.Config G l) :
        YM.Lattice.faceValue V (x, ⟨(i, j), hij⟩) =
          V (x, i) * (V (x + (YM.Lattice.step i : YM.Lattice.Site l), j) *
            ((V (x + (YM.Lattice.step j : YM.Lattice.Site l), i))⁻¹ * (V (x, j))⁻¹)) := by
      simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
        YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
        YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
      congr 4 <;> abel_nf
    rw [hface_eq, hface_eq]
    have hxj : a ≤ ((x + (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      by_cases hj : j = YM.timeAxis
      · subst hj
        have hlt_b : (x YM.timeAxis).val < a + m := by
          unfold slabPlaqWeight at hw0; dsimp only at hw0
          simp only [↓reduceIte] at hw0
          by_cases h : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
          · exact h.2
          · rw [if_neg h] at hw0; exact absurd rfl hw0
        have hval : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
            (x YM.timeAxis).val + 1 := by
          have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
              x YM.timeAxis + 1 := by
            simp [YM.Lattice.step_apply]
          rw [hs, ZMod.val_add, ZMod.val_one l.val, Nat.mod_eq_of_lt (by have := hw.hi_lt; omega)]
        omega
      · rw [hstep_sp x j hj]; exact hrange
    have hxi : a ≤ ((x + (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      rw [hstep_sp x i hi3]; exact hrange
    have hxij : a ≤ ((x + (YM.Lattice.step i : YM.Lattice.Site l) +
        (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step i : YM.Lattice.Site l) +
        (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      rw [add_right_comm, hstep_sp (x + (YM.Lattice.step j : YM.Lattice.Site l)) i hi3]; exact hxj
    have hxji : a ≤ ((x + (YM.Lattice.step j : YM.Lattice.Site l) +
        (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step j : YM.Lattice.Site l) +
        (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      rw [hstep_sp (x + (YM.Lattice.step j : YM.Lattice.Site l)) i hi3]; exact hxj
    have e1 := assembleSlab_extract_eq_on_window l a m hw U (x, i) hrange hxi
    have e2 := assembleSlab_extract_eq_on_window l a m hw U
      (x + (YM.Lattice.step i : YM.Lattice.Site l), j) hxi hxij
    have e3 := assembleSlab_extract_eq_on_window l a m hw U
      (x + (YM.Lattice.step j : YM.Lattice.Site l), i) hxj hxji
    have e4 := assembleSlab_extract_eq_on_window l a m hw U (x, j) hrange hxj
    rw [e1, e2, e3, e4]

/-- If two configurations `A, B` agree on every edge with both endpoints inside `[a, a + m]`,
then they have the exact same `slabEnergy l a m`. -/
theorem slabEnergy_congr_window {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (hw : SeamDisjointWindow l a m) (A B : YM.Wilson.Config G l)
    (hwin : ∀ e : YM.Lattice.Edge (YM.Lattice.Site l),
      a ≤ (e.1 YM.timeAxis).val ∧ (e.1 YM.timeAxis).val ≤ a + m →
      a ≤ ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m →
      A e = B e) :
    slabEnergy l a m A = slabEnergy l a m B := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  haveI : Fact (1 < l.val) := ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
  unfold slabEnergy
  apply Finset.sum_congr rfl
  intro p _
  by_cases hw0 : slabPlaqWeight l a m p = 0
  · simp [hw0]
  · congr 2
    rcases p with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
    change i < j at hij
    have hi3 : i ≠ YM.timeAxis := by
      intro h; subst h
      have hjlt : j.val < 4 := j.isLt
      have hilt : YM.timeAxis.val < j.val := hij
      have h3 : YM.timeAxis.val = 3 := rfl
      omega
    have hstep_sp (y : YM.Lattice.Site l) (k : YM.Axis) (hk : k ≠ YM.timeAxis) :
        (y + (YM.Lattice.step k : YM.Lattice.Site l)) YM.timeAxis = y YM.timeAxis := by
      simp [YM.Lattice.step_apply, Ne.symm hk]
    have hrange : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val ≤ a + m := by
      unfold slabPlaqWeight at hw0; dsimp only at hw0
      by_cases hj : j = YM.timeAxis
      · simp only [hj, ↓reduceIte] at hw0
        by_cases h1 : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
        · omega
        · rw [if_neg h1] at hw0; exact absurd rfl hw0
      · simp only [hj, ↓reduceIte] at hw0
        by_cases h1 : (x YM.timeAxis).val = a ∨ (x YM.timeAxis).val = a + m
        · omega
        · rw [if_neg h1] at hw0
          by_cases h2 : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
          · omega
          · rw [if_neg h2] at hw0; exact absurd rfl hw0
    have hface_eq (V : YM.Wilson.Config G l) :
        YM.Lattice.faceValue V (x, ⟨(i, j), hij⟩) =
          V (x, i) * (V (x + (YM.Lattice.step i : YM.Lattice.Site l), j) *
            ((V (x + (YM.Lattice.step j : YM.Lattice.Site l), i))⁻¹ * (V (x, j))⁻¹)) := by
      simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
        YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
        YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
      congr 4 <;> abel_nf
    rw [hface_eq, hface_eq]
    have hxj : a ≤ ((x + (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      by_cases hj : j = YM.timeAxis
      · subst hj
        have hlt_b : (x YM.timeAxis).val < a + m := by
          unfold slabPlaqWeight at hw0; dsimp only at hw0
          simp only [↓reduceIte] at hw0
          by_cases h : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
          · exact h.2
          · rw [if_neg h] at hw0; exact absurd rfl hw0
        have hval : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
            (x YM.timeAxis).val + 1 := by
          have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
              x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
          rw [hs, ZMod.val_add, ZMod.val_one l.val, Nat.mod_eq_of_lt (by have := hw.hi_lt; omega)]
        omega
      · rw [hstep_sp x j hj]; exact hrange
    have hxi : a ≤ ((x + (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      rw [hstep_sp x i hi3]; exact hrange
    have hxij : a ≤ ((x + (YM.Lattice.step i : YM.Lattice.Site l) +
        (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step i : YM.Lattice.Site l) +
        (YM.Lattice.step j : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      rw [add_right_comm, hstep_sp (x + (YM.Lattice.step j : YM.Lattice.Site l)) i hi3]; exact hxj
    have hxji : a ≤ ((x + (YM.Lattice.step j : YM.Lattice.Site l) +
        (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((x + (YM.Lattice.step j : YM.Lattice.Site l) +
        (YM.Lattice.step i : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m := by
      rw [hstep_sp (x + (YM.Lattice.step j : YM.Lattice.Site l)) i hi3]; exact hxj
    rw [hwin (x, i) hrange hxi,
      hwin (x + (YM.Lattice.step i : YM.Lattice.Site l), j) hxi hxij,
      hwin (x + (YM.Lattice.step j : YM.Lattice.Site l), i) hxj hxji,
      hwin (x, j) hrange hxj]

/-- **Exact Time-Reflection Symmetry of `slabEnergy`:** Reflecting a configuration along
`YM.timeAxis` via `YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0` transports the slab
energy on `[a, a + m]` to the reflected seam-disjoint window `[l - (a + m), l - a]`. -/
theorem slabEnergy_timeMirror_eq {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ)
    (hw : SeamDisjointWindow l a m) (U : YM.Wilson.Config G l) :
    slabEnergy l a m (YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0 U) =
      slabEnergy l (l.val - (a + m)) m U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  haveI : Fact (1 < l.val) := ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
  let s := YM.Signed.mirror YM.timeAxis
  let e : Equiv.Perm (YM.Lattice.Face (YM.Lattice.Per l)) :=
    Equiv.ofBijective (YM.Lattice.Face.send s 0)
      ⟨YM.Lattice.Face.injective_send s 0,
       Finite.injective_iff_surjective.mp (YM.Lattice.Face.injective_send s 0)⟩
  unfold slabEnergy
  change ∑ p : YM.Lattice.Face (YM.Lattice.Per l),
      slabPlaqWeight l a m p * G.price (YM.Lattice.faceValue (YM.Lattice.pull s 0 U) p) = _
  have hprice (p : YM.Lattice.Face (YM.Lattice.Per l)) :
      G.price (YM.Lattice.faceValue (YM.Lattice.pull s 0 U) p) =
        G.price (YM.Lattice.faceValue U (e p)) :=
    YM.Lattice.Face.send_price U p s 0 G.price G.price_inv (fun k g => G.price_conj g k)
  simp_rw [hprice]
  have hwt (p : YM.Lattice.Face (YM.Lattice.Per l)) :
      slabPlaqWeight l a m p = slabPlaqWeight l (l.val - (a + m)) m (e p) := by
    rcases p with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
    change i < j at hij
    have hi3 : i ≠ YM.timeAxis := by
      intro h; subst h
      have hjlt : j.val < 4 := j.isLt
      have hilt : YM.timeAxis.val < j.val := hij
      have h3 : YM.timeAxis.val = 3 := rfl
      omega
    have he_axes : (e (x, ⟨(i, j), hij⟩)).2 = ⟨(i, j), hij⟩ := by
      apply Subtype.ext
      change (min i j, max i j) = (i, j)
      rw [min_eq_left hij.le, max_eq_right hij.le]
    have he_site : (e (x, ⟨(i, j), hij⟩)).1 YM.timeAxis =
        if j = YM.timeAxis then -(x YM.timeAxis) - 1 else -(x YM.timeAxis) := by
      change (YM.Lattice.atFace (YM.Lattice.affine s 0 x)
        ((YM.Lattice.posDir i).rotate s) ((YM.Lattice.posDir j).rotate s)) YM.timeAxis = _
      have haff : YM.Lattice.affine s 0 x YM.timeAxis = -(x YM.timeAxis) := by
        simp [YM.Lattice.affine, YM.Signed.act, s, YM.Signed.mirror]
      have hfi : s.flip i = false := by
        simp [s, YM.Signed.mirror, Ne.symm hi3]
      by_cases hj : j = YM.timeAxis
      · subst hj
        have hfj : s.flip YM.timeAxis = true := by simp [s, YM.Signed.mirror]
        have hperm : s.perm YM.timeAxis = YM.timeAxis := rfl
        simp [YM.Lattice.atFace, YM.Lattice.posDir, YM.Lattice.Step.rotate, hfi, hfj, hperm,
          YM.Lattice.Step.vec, YM.Lattice.step_apply, haff, sub_eq_add_neg]
      · have hfj : s.flip j = false := by simp [s, YM.Signed.mirror, Ne.symm hj]
        simp [YM.Lattice.atFace, YM.Lattice.posDir, YM.Lattice.Step.rotate, hfi, hfj, haff, hj]
    unfold slabPlaqWeight
    rw [he_axes, he_site]
    dsimp only
    by_cases hj : j = YM.timeAxis
    · simp only [hj, ↓reduceIte]
      by_cases h1 : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m
      · rw [if_pos h1]
        have hx_ne : x YM.timeAxis ≠ 0 := by
          intro h0; have : (x YM.timeAxis).val = 0 := by rw [h0, ZMod.val_zero]
          have := hw.a_pos; omega
        have hneg_val : (-(x YM.timeAxis)).val = l.val - (x YM.timeAxis).val :=
          zmod_val_neg_of_ne_zero (x YM.timeAxis) hx_ne
        have hval_sub : (-(x YM.timeAxis) - 1).val = l.val - (x YM.timeAxis).val - 1 := by
          have h1le : 1 ≤ (-(x YM.timeAxis)).val := by
            rw [hneg_val]; have := hw.hi_lt; omega
          rw [ZMod.val_sub (by rw [ZMod.val_one l.val]; exact h1le), ZMod.val_one l.val, hneg_val]
        rw [if_pos (by rw [hval_sub]; have := hw.a_pos; have := hw.hi_lt; omega)]
      · rw [if_neg h1, if_neg]
        intro h2
        apply h1
        have hlt : (x YM.timeAxis).val < l.val := ZMod.val_lt _
        by_cases hx0 : x YM.timeAxis = 0
        · rw [hx0, neg_zero, zero_sub] at h2
          have hneg1 : ((-1 : YM.Lattice.Per l)).val = l.val - 1 := by
            rw [zmod_val_neg_of_ne_zero (1 : YM.Lattice.Per l) one_ne_zero, ZMod.val_one l.val]
          rw [hneg1] at h2
          have := hw.a_pos; have := hw.hi_lt; omega
        · have hneg_val : (-(x YM.timeAxis)).val = l.val - (x YM.timeAxis).val :=
            zmod_val_neg_of_ne_zero (x YM.timeAxis) hx0
          have hval_sub : (-(x YM.timeAxis) - 1).val = l.val - (x YM.timeAxis).val - 1 := by
            have h1le : 1 ≤ (-(x YM.timeAxis)).val := by rw [hneg_val]; omega
            rw [ZMod.val_sub (by rw [ZMod.val_one l.val]; exact h1le), ZMod.val_one l.val, hneg_val]
          rw [hval_sub] at h2
          have := hw.a_pos; have := hw.hi_lt; omega
    · simp only [hj, ↓reduceIte]
      have hlt : (x YM.timeAxis).val < l.val := ZMod.val_lt _
      by_cases hx0 : x YM.timeAxis = 0
      · have hv0 : (x YM.timeAxis).val = 0 := by rw [hx0, ZMod.val_zero]
        have hnv0 : (-(x YM.timeAxis)).val = 0 := by rw [hx0, neg_zero, ZMod.val_zero]
        rw [hv0, hnv0]
        have := hw.a_pos; have := hw.hi_lt
        split_ifs <;> first | rfl | omega
      · have hnv : (-(x YM.timeAxis)).val = l.val - (x YM.timeAxis).val :=
          zmod_val_neg_of_ne_zero (x YM.timeAxis) hx0
        rw [hnv]
        have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt
        split_ifs <;> first | rfl | omega
  simp_rw [hwt]
  exact Equiv.sum_comp e fun p =>
    slabPlaqWeight l (l.val - (a + m)) m p * G.price (YM.Lattice.faceValue U p)

theorem slabWeight_timeMirror_eq {G : YM.Gauge} (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (hw : SeamDisjointWindow l a m) (U : YM.Wilson.Config G l) :
    slabWeight l a m β (YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0 U) =
      slabWeight l (l.val - (a + m)) m β U := by
  unfold slabWeight; rw [slabEnergy_timeMirror_eq l a m hw U]

end SlabBoltzmann

-- ============================================================================
-- Section 3: Bounded Marked-Slab Kernel & Linear Operator on L²(SpatialSlice)
-- ============================================================================

section MarkedSlabOperator

/-- Unmarked `m`-step transfer kernel between boundary slices `U_minus` and `U_plus`. -/
def unmarkedSlabKernel (G : YM.Gauge) (l : YM.Lattice.Side) (a m : ℕ) (β : ℝ)
    (U_minus U_plus : SpatialSliceConfig G l) : ℝ :=
  ∫ W, slabWeight l a m β (assembleSlab l a m U_minus U_plus W) ∂slabInteriorPrior G l m

/-- Bare (unscaled by `a_N^{-d}`) marked-slab integral kernel for `Family.O`. -/
def bareMarkedSlabKernel {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ)
    (U_minus U_plus : SpatialSliceConfig G (C.side N p)) : ℂ :=
  ∫ W,
    (C.localSection d).places
      ((C.labels.level d).scaled (C.path.levels.clock.threshold N)⁻¹
        ((C.factory d N p).terminal.symm v))
      o (assembleSlab (C.side N p) a m U_minus U_plus W) *
    (slabWeight (C.side N p) a m (C.beta N p)
      (assembleSlab (C.side N p) a m U_minus U_plus W) : ℂ)
    ∂slabInteriorPrior G (C.side N p) m

/-- Full marked-slab integral kernel for `Family.O N p v o` between enclosing boundary slices
`U_minus` (at time `a`) and `U_plus` (at time `a + m`). -/
def markedSlabKernel {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ)
    (U_minus U_plus : SpatialSliceConfig G (C.side N p)) : ℂ :=
  ∫ W,
    C.O N p v o (assembleSlab (C.side N p) a m U_minus U_plus W) *
    (slabWeight (C.side N p) a m (C.beta N p)
      (assembleSlab (C.side N p) a m U_minus U_plus W) : ℂ)
    ∂slabInteriorPrior G (C.side N p) m

/-- Exact extraction of the literal engineering mesh factor
`((C.S.a N : ℂ) ^ d)⁻¹ = ((C.S.denominator N).val : ℂ) ^ d` from `markedSlabKernel`. -/
theorem markedSlabKernel_eq_mesh_mul_bare {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ)
    (U_minus U_plus : SpatialSliceConfig G (C.side N p)) :
    markedSlabKernel C N p d v o a m U_minus U_plus =
      ((C.S.denominator N).val : ℂ) ^ d *
        bareMarkedSlabKernel C N p d v o a m U_minus U_plus := by
  unfold markedSlabKernel bareMarkedSlabKernel
  simp_rw [familyO_unfold, familyO_mesh_factor_eq, mul_assoc]
  exact integral_const_mul _ _

/-- Pointwise bound on `markedSlabKernel` in terms of the bare stencil supremum, the literal
mesh factor `((C.S.denominator N).val : ℝ) ^ d`, and the positive unmarked transfer kernel. -/
theorem markedSlabKernel_norm_le_unmarked {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ)
    (M_bare : ℝ) (hM : ∀ U : YM.Wilson.Config G (C.side N p),
      ‖(C.localSection d).places
        ((C.labels.level d).scaled (C.path.levels.clock.threshold N)⁻¹
          ((C.factory d N p).terminal.symm v)) o U‖ ≤ M_bare)
    (U_minus U_plus : SpatialSliceConfig G (C.side N p)) :
    ‖markedSlabKernel C N p d v o a m U_minus U_plus‖ ≤
      M_bare * ((C.S.denominator N).val : ℝ) ^ d *
        unmarkedSlabKernel G (C.side N p) a m (C.beta N p) U_minus U_plus := by
  rw [markedSlabKernel_eq_mesh_mul_bare, norm_mul, norm_pow, Complex.norm_natCast]
  have hbare : ‖bareMarkedSlabKernel C N p d v o a m U_minus U_plus‖ ≤
      M_bare * unmarkedSlabKernel G (C.side N p) a m (C.beta N p) U_minus U_plus := by
    unfold bareMarkedSlabKernel unmarkedSlabKernel
    rw [← integral_const_mul]
    have hint : Integrable (fun W => M_bare * slabWeight (C.side N p) a m (C.beta N p)
        (assembleSlab (C.side N p) a m U_minus U_plus W))
        (slabInteriorPrior G (C.side N p) m) := by
      have hc : Continuous (fun W : SlabInteriorConfig G (C.side N p) m =>
          M_bare * slabWeight (C.side N p) a m (C.beta N p)
            (assembleSlab (C.side N p) a m U_minus U_plus W)) :=
        continuous_const.mul ((continuous_slabWeight _ _ _ _).comp
          ((continuous_assembleSlab _ _ _).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ hint ?_)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · refine Eventually.of_forall fun W => ?_
      dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (slabWeight_pos _ _ _ _ _).le]
      exact mul_le_mul_of_nonneg_right (hM _) (slabWeight_pos _ _ _ _ _).le
  calc
    ((C.S.denominator N).val : ℝ) ^ d * ‖bareMarkedSlabKernel C N p d v o a m U_minus U_plus‖
        ≤ ((C.S.denominator N).val : ℝ) ^ d *
            (M_bare * unmarkedSlabKernel G (C.side N p) a m (C.beta N p) U_minus U_plus) :=
          mul_le_mul_of_nonneg_left hbare (by positivity)
    _ = M_bare * ((C.S.denominator N).val : ℝ) ^ d *
          unmarkedSlabKernel G (C.side N p) a m (C.beta N p) U_minus U_plus := by ring

/-- Continuity of `markedSlabKernel` on the compact product `SpatialSliceConfig × SpatialSliceConfig`. -/
theorem continuous_markedSlabKernel {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ) :
    Continuous (Function.uncurry (markedSlabKernel C N p d v o a m)) := by
  let F : (SpatialSliceConfig G (C.side N p) × SpatialSliceConfig G (C.side N p)) →
      SlabInteriorConfig G (C.side N p) m → ℂ :=
    fun q W =>
      C.O N p v o (assembleSlab (C.side N p) a m q.1 q.2 W) *
      (slabWeight (C.side N p) a m (C.beta N p) (assembleSlab (C.side N p) a m q.1 q.2 W) : ℂ)
  have hF_cont : Continuous (Function.uncurry F) := by
    have ha : Continuous (fun r : (SpatialSliceConfig G (C.side N p) ×
        SpatialSliceConfig G (C.side N p)) × SlabInteriorConfig G (C.side N p) m =>
        assembleSlab (C.side N p) a m r.1.1 r.1.2 r.2) :=
      (continuous_assembleSlab _ _ _).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact ((C.continuousO N p d v o).comp ha).mul
      (Complex.continuous_ofReal.comp ((continuous_slabWeight _ _ _ _).comp ha))
  obtain ⟨K, hK⟩ := (isCompact_range hF_cont.norm).bddAbove
  refine continuous_iff_continuousAt.mpr fun q₀ => ?_
  refine continuousAt_of_dominated (bound := fun _ => max K 0) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun q =>
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun q => Eventually.of_forall fun W =>
      (hK ⟨(q, W), rfl⟩).trans (le_max_left _ _)
  · exact Eventually.of_forall fun W =>
      (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Uniform supremum bound on `markedSlabKernel` over all boundary slice pairs. -/
theorem markedSlabKernel_uniform_bound {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U_minus U_plus : SpatialSliceConfig G (C.side N p),
      ‖markedSlabKernel C N p d v o a m U_minus U_plus‖ ≤ B := by
  obtain ⟨b, hb⟩ := (isCompact_range (continuous_markedSlabKernel C N p d v o a m).norm).bddAbove
  exact ⟨max b 0, le_max_right _ _, fun U1 U2 => (hb ⟨(U1, U2), rfl⟩).trans (le_max_left _ _)⟩

/-- 3D gauge action on a single spatial slice configuration. -/
def spatialGauge {G : YM.Gauge} {l : YM.Lattice.Side}
    (g : SpatialSite l → G.El) (U : SpatialSliceConfig G l) : SpatialSliceConfig G l :=
  fun ⟨x, i⟩ =>
    g x * U (x, i) * (g (fun j => x j + if j = i then 1 else 0))⁻¹

/-- Boundary-induced shift on `SlabInteriorConfig G l m`: leaves interior spatial slices
fixed, multiplies layer `0` temporal links on the left by `g_minus`, and multiplies layer
`m - 1` temporal links on the right by `g_plus⁻¹`. -/
def shiftInteriorGauge {G : YM.Gauge} {l : YM.Lattice.Side} {m : ℕ}
    (g_minus g_plus : SpatialSite l → G.El) :
    SlabInteriorConfig G l m → SlabInteriorConfig G l m :=
  Prod.map id fun f k x =>
    (if k.val = 0 then g_minus x else 1) * f k x * (if k.val + 1 = m then (g_plus x)⁻¹ else 1)

/-- `shiftInteriorGauge` preserves the normalized product Haar probability measure
`slabInteriorPrior G l m`. -/
theorem measurePreserving_shiftInteriorGauge {G : YM.Gauge} (l : YM.Lattice.Side) (m : ℕ)
    (g_minus g_plus : SpatialSite l → G.El) :
    MeasurePreserving (shiftInteriorGauge (G := G) (l := l) (m := m) g_minus g_plus)
      (slabInteriorPrior G l m) (slabInteriorPrior G l m) := by
  unfold slabInteriorPrior shiftInteriorGauge
  have htm_mp : MeasurePreserving
      (fun (f : Fin m → SpatialSite l → G.El) k x =>
        (if k.val = 0 then g_minus x else 1) * f k x * (if k.val + 1 = m then (g_plus x)⁻¹ else 1))
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar) :=
    measurePreserving_pi _ _
      (f := fun (k : Fin m) (f : SpatialSite l → G.El) x =>
        (if k.val = 0 then g_minus x else 1) * f x * (if k.val + 1 = m then (g_plus x)⁻¹ else 1))
      fun k =>
        measurePreserving_pi _ _
          (f := fun (x : SpatialSite l) (u : G.El) =>
            (if k.val = 0 then g_minus x else 1) * u * (if k.val + 1 = m then (g_plus x)⁻¹ else 1))
          fun x => G.preserve_two_sided _ _
  exact (MeasurePreserving.id (Measure.pi fun _ : Fin (m - 1) => spatialPrior G l)).prod htm_mp

/-- Full-torus gauge transformation extending `(g_minus, g_plus)` on slices `a` and `a + m`
by `1` on all other slices. -/
def boundaryGaugeExt {G : YM.Gauge} {l : YM.Lattice.Side} (a m : ℕ)
    (g_minus g_plus : SpatialSite l → G.El) : YM.Lattice.Site l → G.El :=
  fun x =>
    if (x YM.timeAxis).val = a then g_minus (spatialProj x)
    else if (x YM.timeAxis).val = a + m then g_plus (spatialProj x)
    else 1

/-- Pointwise window agreement between `assembleSlab` with boundary gauges + `shiftInteriorGauge`
and `YM.Lattice.gauge (boundaryGaugeExt a m g_minus g_plus)`. -/
private lemma assembleSlab_spatialGauge_eq_on_window {G : YM.Gauge} (l : YM.Lattice.Side)
    (a m : ℕ) (hw : SeamDisjointWindow l a m)
    (g_minus g_plus : SpatialSite l → G.El)
    (U_minus U_plus : SpatialSliceConfig G l) (W : SlabInteriorConfig G l m) :
    ∀ e : YM.Lattice.Edge (YM.Lattice.Site l),
      a ≤ (e.1 YM.timeAxis).val ∧ (e.1 YM.timeAxis).val ≤ a + m →
      a ≤ ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ∧
        ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site l)) YM.timeAxis).val ≤ a + m →
      assembleSlab l a m (spatialGauge g_minus U_minus) (spatialGauge g_plus U_plus)
          (shiftInteriorGauge g_minus g_plus W) e =
        YM.Lattice.gauge (boundaryGaugeExt a m g_minus g_plus)
          (assembleSlab l a m U_minus U_plus W) e := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  haveI : Fact (1 < l.val) := ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
  rintro ⟨x, μ⟩ h1 h2
  dsimp only at h1 h2
  unfold YM.Lattice.gauge assembleSlab
  dsimp only
  by_cases hμ : μ.val < 3
  · rw [dif_pos hμ, dif_pos hμ]
    have hμ_ne : μ ≠ YM.timeAxis := by
      intro h; subst h; simp [YM.timeAxis] at hμ
    have hstep_t : (x + (YM.Lattice.step μ : YM.Lattice.Site l)) YM.timeAxis = x YM.timeAxis := by
      simp [YM.Lattice.step_apply, Ne.symm hμ_ne]
    have hstep_sp : spatialProj (x + (YM.Lattice.step μ : YM.Lattice.Site l)) =
        fun j : YM.SpaceAxis => spatialProj x j + if j = ⟨μ.val, hμ⟩ then 1 else 0 := by
      funext j
      simp only [spatialProj, Pi.add_apply, YM.Lattice.step_apply]
      by_cases hj : j = ⟨μ.val, hμ⟩
      · simp [hj]
      · have hj' : j.castSucc ≠ μ := fun h => hj (Fin.ext (by simpa using congrArg Fin.val h))
        simp [hj, hj']
    have hm0 : m ≠ 0 := by have := hw.m_pos; omega
    by_cases hta : (x YM.timeAxis).val = a
    · simp only [hta, ↓reduceIte, hstep_t, boundaryGaugeExt, spatialGauge, hstep_sp]
    · by_cases htb : (x YM.timeAxis).val = a + m
      · have hne : a + m ≠ a := by omega
        simp only [htb, hne, ↓reduceIte, hstep_t, boundaryGaugeExt, spatialGauge, hstep_sp]
      · have hmid : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := by omega
        simp only [hta, htb, hmid, ↓reduceIte, hstep_t, boundaryGaugeExt, shiftInteriorGauge,
          Prod.map, id_eq, one_mul, inv_one, mul_one]
  · rw [dif_neg hμ, dif_neg hμ]
    have hμ_t : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
    subst hμ_t
    have hlt_b : (x YM.timeAxis).val < a + m := by
      by_contra hge
      have htb : (x YM.timeAxis).val = a + m := by omega
      have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
      have hv : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
          (a + m + 1) % l.val := by rw [hs, ZMod.val_add, ZMod.val_one l.val, htb]
      have hlt1 : a + m + 1 < l.val ∨ a + m + 1 = l.val := by have := hw.hi_lt; omega
      rcases hlt1 with hlt1 | heq1
      · rw [Nat.mod_eq_of_lt hlt1] at hv; omega
      · rw [heq1, Nat.mod_self] at hv; have := hw.a_pos; omega
    have htm : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := ⟨h1.1, hlt_b⟩
    rw [dif_pos htm, dif_pos htm]
    have hstep_sp : spatialProj (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) =
        spatialProj x := by
      funext j
      have hj : j.castSucc ≠ YM.timeAxis := by
        intro h; have := congrArg Fin.val h; simp [YM.timeAxis] at this; omega
      simp [spatialProj, YM.Lattice.step_apply, hj]
    have hval_next : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis).val =
        (x YM.timeAxis).val + 1 := by
      have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site l)) YM.timeAxis =
          x YM.timeAxis + 1 := by simp [YM.Lattice.step_apply]
      rw [hs, ZMod.val_add, ZMod.val_one l.val, Nat.mod_eq_of_lt (by have := hw.hi_lt; omega)]
    have hiff1 : ((x YM.timeAxis).val - a = 0) ↔ ((x YM.timeAxis).val = a) := by omega
    have hiff2 : ((x YM.timeAxis).val - a + 1 = m) ↔ ((x YM.timeAxis).val + 1 = a + m) := by omega
    have hne_am : (x YM.timeAxis).val ≠ a + m := by omega
    have hne_a1 : (x YM.timeAxis).val + 1 ≠ a := by omega
    dsimp only [shiftInteriorGauge, Prod.map, boundaryGaugeExt]
    rw [hstep_sp, hval_next, if_neg hne_am, if_neg hne_a1]
    by_cases ha0 : (x YM.timeAxis).val = a
    · have ha0' : (x YM.timeAxis).val - a = 0 := hiff1.mpr ha0
      rw [if_pos ha0, if_pos ha0']
      by_cases hb0 : (x YM.timeAxis).val + 1 = a + m
      · have hb0' : (x YM.timeAxis).val - a + 1 = m := hiff2.mpr hb0
        rw [if_pos hb0, if_pos hb0']
      · have hb0' : (x YM.timeAxis).val - a + 1 ≠ m := fun h => hb0 (hiff2.mp h)
        rw [if_neg hb0, if_neg hb0', inv_one]
    · have ha0' : (x YM.timeAxis).val - a ≠ 0 := fun h => ha0 (hiff1.mp h)
      rw [if_neg ha0, if_neg ha0']
      by_cases hb0 : (x YM.timeAxis).val + 1 = a + m
      · have hb0' : (x YM.timeAxis).val - a + 1 = m := hiff2.mpr hb0
        rw [if_pos hb0, if_pos hb0']
      · have hb0' : (x YM.timeAxis).val - a + 1 ≠ m := fun h => hb0 (hiff2.mp h)
        rw [if_neg hb0, if_neg hb0', inv_one]

private lemma markedSlabKernel_gaugeInvariant_integrand {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d) (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    (g_minus g_plus : SpatialSite (C.side N p) → G.El)
    (U_minus U_plus : SpatialSliceConfig G (C.side N p))
    (W : SlabInteriorConfig G (C.side N p) m) :
    C.O N p v o (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
        (spatialGauge g_plus U_plus) (shiftInteriorGauge g_minus g_plus W)) *
      (slabWeight (C.side N p) a m (C.beta N p)
        (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
          (spatialGauge g_plus U_plus) (shiftInteriorGauge g_minus g_plus W)) : ℂ) =
    C.O N p v o (assembleSlab (C.side N p) a m U_minus U_plus W) *
      (slabWeight (C.side N p) a m (C.beta N p)
        (assembleSlab (C.side N p) a m U_minus U_plus W) : ℂ) := by
  have hwin := assembleSlab_spatialGauge_eq_on_window (C.side N p) a m hw g_minus g_plus
    U_minus U_plus W
  have hO : C.O N p v o (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
      (spatialGauge g_plus U_plus) (shiftInteriorGauge g_minus g_plus W)) =
      C.O N p v o (assembleSlab (C.side N p) a m U_minus U_plus W) := by
    have h1 : C.O N p v o (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
        (spatialGauge g_plus U_plus) (shiftInteriorGauge g_minus g_plus W)) =
        C.O N p v o (YM.Lattice.gauge (boundaryGaugeExt a m g_minus g_plus)
          (assembleSlab (C.side N p) a m U_minus U_plus W)) := by
      apply familyO_localOn_timeSlab C hC hfit v o
      intro e he1 he2
      exact hwin e (timeSlab_mem_window hw he he1) (timeSlab_mem_window hw he he2)
    rw [h1]
    exact C.invariant hC N p d v o (boundaryGaugeExt a m g_minus g_plus)
      (assembleSlab (C.side N p) a m U_minus U_plus W)
  have hW : slabWeight (C.side N p) a m (C.beta N p)
      (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
        (spatialGauge g_plus U_plus) (shiftInteriorGauge g_minus g_plus W)) =
      slabWeight (C.side N p) a m (C.beta N p)
        (assembleSlab (C.side N p) a m U_minus U_plus W) := by
    unfold slabWeight
    rw [slabEnergy_congr_window (C.side N p) a m hw _ _ hwin, slabEnergy_gauge]
  rw [hO, hW]

private lemma integral_comp_measurePreserving {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {φ : α → α} (hφ : MeasurePreserving φ μ μ)
    {f : α → ℂ} (hf : Continuous f) :
    (∫ x, f x ∂μ) = ∫ x, f (φ x) ∂μ := by
  have h := integral_map hφ.aemeasurable (by rw [hφ.map_eq]; exact hf.aestronglyMeasurable)
  rwa [hφ.map_eq] at h

/-- **Boundary Gauge Invariance of `markedSlabKernel`:** Applying independent 3D gauge
transformations `g_minus` on slice `a` and `g_plus` on slice `a + m` leaves
`markedSlabKernel` unchanged. -/
theorem markedSlabKernel_gaugeInvariant {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d) (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    (g_minus g_plus : SpatialSite (C.side N p) → G.El)
    (U_minus U_plus : SpatialSliceConfig G (C.side N p)) :
    markedSlabKernel C N p d v o a m
        (spatialGauge g_minus U_minus) (spatialGauge g_plus U_plus) =
      markedSlabKernel C N p d v o a m U_minus U_plus := by
  unfold markedSlabKernel
  have ha_cont : Continuous (fun W : SlabInteriorConfig G (C.side N p) m =>
      assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
        (spatialGauge g_plus U_plus) W) :=
    (continuous_assembleSlab (C.side N p) a m).comp
      ((continuous_const (y := spatialGauge g_minus U_minus)).prodMk
        ((continuous_const (y := spatialGauge g_plus U_plus)).prodMk continuous_id))
  have hG_cont : Continuous (fun W : SlabInteriorConfig G (C.side N p) m =>
      C.O N p v o (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
        (spatialGauge g_plus U_plus) W) *
      (slabWeight (C.side N p) a m (C.beta N p)
        (assembleSlab (C.side N p) a m (spatialGauge g_minus U_minus)
          (spatialGauge g_plus U_plus) W) : ℂ)) :=
    ((C.continuousO N p d v o).comp ha_cont).mul
      (Complex.continuous_ofReal.comp
        ((continuous_slabWeight (C.side N p) a m (C.beta N p)).comp ha_cont))
  rw [integral_comp_measurePreserving
    (measurePreserving_shiftInteriorGauge (G := G) (C.side N p) m g_minus g_plus) hG_cont]
  exact integral_congr_ae (Eventually.of_forall
    (markedSlabKernel_gaugeInvariant_integrand C hC hfit v o hw he g_minus g_plus U_minus U_plus))

/-- Raw integral operator associated with a continuous kernel `K : Ω × Ω → ℂ` on a compact
probability space `(Ω, μ)`, evaluated pointwise on any `ψ : Lp ℂ 2 μ`. -/
def integralOpFun {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → Ω → ℂ) (ψ : Lp ℂ 2 μ) (x : Ω) : ℂ :=
  ∫ y, K x y * ψ y ∂μ

/-- For a continuous kernel `K` uniformly bounded by `B ≥ 0` on a compact probability space
`(Ω, μ)`, `integralOpFun μ K ψ` belongs to `MemLp 2 μ` with `eLpNorm ≤ ENNReal.ofReal B * eLpNorm ψ`. -/
lemma memLp_integralOpFun {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [FirstCountableTopology Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : Ω → Ω → ℂ} (hK : Continuous (Function.uncurry K))
    {B : ℝ} (hB : 0 ≤ B) (hKB : ∀ x y, ‖K x y‖ ≤ B) (ψ : Lp ℂ 2 μ) :
    MemLp (integralOpFun μ K ψ) 2 μ ∧
      ∀ x, ‖integralOpFun μ K ψ x‖ ≤ B * ‖ψ‖ := by
  have hψ_int : Integrable (fun y => ψ y) μ :=
    (Lp.memLp ψ).integrable one_le_two
  have hL1_le_L2 : ∫ y, ‖ψ y‖ ∂μ ≤ ‖ψ‖ := by
    have h1 : eLpNorm (fun y => ψ y) 1 μ ≤ eLpNorm (fun y => ψ y) 2 μ := by
      simpa using eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
        (Lp.aestronglyMeasurable ψ)
    have hL1 : ENNReal.ofReal (∫ y, ‖ψ y‖ ∂μ) = eLpNorm (fun y => ψ y) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hψ_int]
    have hL2 : ENNReal.ofReal ‖ψ‖ = eLpNorm (fun y => ψ y) 2 μ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp ψ).eLpNorm_ne_top]
    rw [← hL1, ← hL2] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg ψ)).mp h1
  have hpt : ∀ x, ‖integralOpFun μ K ψ x‖ ≤ B * ‖ψ‖ := by
    intro x
    unfold integralOpFun
    have hmul_le : ∀ y, ‖K x y * ψ y‖ ≤ B * ‖ψ y‖ := fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hKB x y) (norm_nonneg _)
    calc
      ‖∫ y, K x y * ψ y ∂μ‖ ≤ ∫ y, ‖K x y * ψ y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B * ‖ψ y‖ ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hψ_int.norm.const_mul B) (Eventually.of_forall hmul_le)
      _ = B * ∫ y, ‖ψ y‖ ∂μ := integral_const_mul _ _
      _ ≤ B * ‖ψ‖ := mul_le_mul_of_nonneg_left hL1_le_L2 hB
  have hcont : Continuous (integralOpFun μ K ψ) := by
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine continuousAt_of_dominated (bound := fun y => B * ‖ψ y‖) ?_ ?_
      (hψ_int.norm.const_mul B) ?_
    · exact Eventually.of_forall fun x =>
        ((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable ψ)
    · exact Eventually.of_forall fun x => Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hKB x y) (norm_nonneg _)
    · exact Eventually.of_forall fun y =>
        ((hK.comp (continuous_id.prodMk continuous_const)).continuousAt).mul continuousAt_const
  refine ⟨MemLp.of_bound hcont.aestronglyMeasurable (B * ‖ψ‖) (Eventually.of_forall hpt), hpt⟩

/-- Continuous linear operator `Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` induced by a continuous integral kernel
`K` on a compact probability space `(Ω, μ)`. -/
def integralOp {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [FirstCountableTopology Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → Ω → ℂ) (hK : Continuous (Function.uncurry K)) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let B : ℝ := max (sSup (Set.range fun q : Ω × Ω => ‖K q.1 q.2‖)) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hKB : ∀ x y, ‖K x y‖ ≤ B := fun x y =>
    (le_csSup (isCompact_range hK.norm).bddAbove ⟨(x, y), rfl⟩).trans (le_max_left _ _)
  have hint_prod (x : Ω) (ψ : Lp ℂ 2 μ) : Integrable (fun y => K x y * ψ y) μ := by
    have hψ_int : Integrable (fun y => ψ y) μ := (Lp.memLp ψ).integrable one_le_two
    refine (hψ_int.norm.const_mul B).mono'
      (((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        (Lp.aestronglyMeasurable ψ))
      (Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hKB x y) (norm_nonneg _))
  LinearMap.mkContinuous
    { toFun := fun ψ => (memLp_integralOpFun μ hK hB hKB ψ).1.toLp (integralOpFun μ K ψ)
      map_add' := fun ψ₁ ψ₂ => by
        refine Lp.ext ?_
        have h1 := (memLp_integralOpFun μ hK hB hKB (ψ₁ + ψ₂)).1.coeFn_toLp
        have h2 := (memLp_integralOpFun μ hK hB hKB ψ₁).1.coeFn_toLp
        have h3 := (memLp_integralOpFun μ hK hB hKB ψ₂).1.coeFn_toLp
        have h4 := Lp.coeFn_add
          ((memLp_integralOpFun μ hK hB hKB ψ₁).1.toLp (integralOpFun μ K ψ₁))
          ((memLp_integralOpFun μ hK hB hKB ψ₂).1.toLp (integralOpFun μ K ψ₂))
        filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
        rw [hx1, hx4, Pi.add_apply, hx2, hx3]
        unfold integralOpFun
        rw [← integral_add (hint_prod x ψ₁) (hint_prod x ψ₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ψ₁ ψ₂] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c ψ => by
        refine Lp.ext ?_
        have h1 := (memLp_integralOpFun μ hK hB hKB (c • ψ)).1.coeFn_toLp
        have h2 := (memLp_integralOpFun μ hK hB hKB ψ).1.coeFn_toLp
        have h3 := Lp.coeFn_smul c
          ((memLp_integralOpFun μ hK hB hKB ψ).1.toLp (integralOpFun μ K ψ))
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, RingHom.id_apply, hx3, Pi.smul_apply, hx2]
        unfold integralOpFun
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
    B
    (fun ψ => by
      have hpt := (memLp_integralOpFun μ hK hB hKB ψ).2
      rw [Lp.norm_def]
      have hle : eLpNorm ((memLp_integralOpFun μ hK hB hKB ψ).1.toLp (integralOpFun μ K ψ)) 2 μ ≤
          ENNReal.ofReal (B * ‖ψ‖) := by
        calc
          eLpNorm ((memLp_integralOpFun μ hK hB hKB ψ).1.toLp (integralOpFun μ K ψ)) 2 μ
              = eLpNorm (integralOpFun μ K ψ) 2 μ :=
                eLpNorm_congr_ae (memLp_integralOpFun μ hK hB hKB ψ).1.coeFn_toLp
          _ ≤ μ Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (B * ‖ψ‖) :=
                eLpNorm_le_of_ae_bound (Eventually.of_forall hpt)
          _ = ENNReal.ofReal (B * ‖ψ‖) := by simp [measure_univ]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (mul_nonneg hB (norm_nonneg ψ))] at htr)

/-- A.e. evaluation of `integralOp`. -/
lemma integralOp_coeFn {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [FirstCountableTopology Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → Ω → ℂ) (hK : Continuous (Function.uncurry K)) (ψ : Lp ℂ 2 μ) :
    (integralOp μ K hK ψ : Ω → ℂ) =ᵐ[μ] integralOpFun μ K ψ := by
  unfold integralOp
  exact (memLp_integralOpFun μ hK (le_max_right _ _)
    (fun x y => (le_csSup (isCompact_range hK.norm).bddAbove ⟨(x, y), rfl⟩).trans (le_max_left _ _))
    ψ).1.coeFn_toLp

/-- Operator-norm bound for `integralOp`: if `‖K x y‖ ≤ C_bound` uniformly (`0 ≤ C_bound`),
then `‖integralOp μ K hK‖ ≤ C_bound`. -/
theorem integralOp_norm_le {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [FirstCountableTopology Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : Ω → Ω → ℂ) (hK : Continuous (Function.uncurry K))
    {C_bound : ℝ} (hC : 0 ≤ C_bound) (hKC : ∀ x y, ‖K x y‖ ≤ C_bound) :
    ‖integralOp μ K hK‖ ≤ C_bound := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun ψ => ?_
  have hpt := (memLp_integralOpFun μ hK hC hKC ψ).2
  rw [Lp.norm_def]
  have hle : eLpNorm (integralOp μ K hK ψ) 2 μ ≤ ENNReal.ofReal (C_bound * ‖ψ‖) := by
    calc
      eLpNorm (integralOp μ K hK ψ) 2 μ
          = eLpNorm (integralOpFun μ K ψ) 2 μ := eLpNorm_congr_ae (integralOp_coeFn μ K hK ψ)
      _ ≤ μ Set.univ ^ (ENNReal.toReal 2)⁻¹ * ENNReal.ofReal (C_bound * ‖ψ‖) :=
            eLpNorm_le_of_ae_bound (Eventually.of_forall hpt)
      _ = ENNReal.ofReal (C_bound * ‖ψ‖) := by simp [measure_univ]
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg ψ))] at htr

/-- **Bounded Marked-Slab Operator** for `Family.O N p v o` between enclosing boundary slices
`a` and `a + m` on `Lp ℂ 2 (spatialPrior G (C.side N p))`. -/
def markedSlabOp {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ) :
    Lp ℂ 2 (spatialPrior G (C.side N p)) →L[ℂ] Lp ℂ 2 (spatialPrior G (C.side N p)) :=
  integralOp (spatialPrior G (C.side N p))
    (markedSlabKernel C N p d v o a m)
    (continuous_markedSlabKernel C N p d v o a m)

/-- Explicit operator-norm bound for `markedSlabOp` preserving the literal mesh factor
`((C.S.denominator N).val : ℝ) ^ d`. -/
theorem markedSlabOp_norm_le {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) (a m : ℕ)
    {M_bare K_max : ℝ} (hM_nn : 0 ≤ M_bare) (hK_nn : 0 ≤ K_max)
    (hM : ∀ U : YM.Wilson.Config G (C.side N p),
      ‖(C.localSection d).places
        ((C.labels.level d).scaled (C.path.levels.clock.threshold N)⁻¹
          ((C.factory d N p).terminal.symm v)) o U‖ ≤ M_bare)
    (hK : ∀ U_minus U_plus : SpatialSliceConfig G (C.side N p),
      unmarkedSlabKernel G (C.side N p) a m (C.beta N p) U_minus U_plus ≤ K_max) :
    ‖markedSlabOp C N p d v o a m‖ ≤
      M_bare * ((C.S.denominator N).val : ℝ) ^ d * K_max := by
  refine integralOp_norm_le _ _ _ (by positivity) fun U_minus U_plus => ?_
  calc
    ‖markedSlabKernel C N p d v o a m U_minus U_plus‖
        ≤ M_bare * ((C.S.denominator N).val : ℝ) ^ d *
            unmarkedSlabKernel G (C.side N p) a m (C.beta N p) U_minus U_plus :=
          markedSlabKernel_norm_le_unmarked C N p d v o a m M_bare hM U_minus U_plus
    _ ≤ M_bare * ((C.S.denominator N).val : ℝ) ^ d * K_max :=
          mul_le_mul_of_nonneg_left (hK U_minus U_plus) (by positivity)

/-- **Concrete Grade-4 `F_{01}^2` Marked-Slab Operator:** Specialization of `markedSlabOp` to
the concrete grade-4 magnetic curvature-squared token `bareMagCurvSqCoeff C N p`, carrying
the literal engineering mesh factor `((C.S.denominator N).val : ℂ) ^ 4`. -/
def grade4MagCurvSqSlabOp {G : YM.Gauge} (C : YM.Family G) (N p : ℕ)
    (o : YM.Lattice.Site (C.side N p)) (a m : ℕ) :
    Lp ℂ 2 (spatialPrior G (C.side N p)) →L[ℂ] Lp ℂ 2 (spatialPrior G (C.side N p)) :=
  markedSlabOp C N p 4 (bareMagCurvSqCoeff C N p) o a m

end MarkedSlabOperator

-- ============================================================================
-- Section 4: Exact Oriented OS-Adjoint Relation on the Seam-Disjoint Window
-- ============================================================================

section OrientedOSAdjoint

/-- Time-reversal involution on interior slab configurations `SlabInteriorConfig G l m`:
reverses the order of the `m - 1` interior spatial slices (`k ↦ m - 2 - k`) and reverses AND
inverts the `m` interior temporal link layers (`k ↦ m - 1 - k`, `u ↦ u⁻¹`). -/
def reflectInterior {G : YM.Gauge} {l : YM.Lattice.Side} {m : ℕ}
    (W : SlabInteriorConfig G l m) : SlabInteriorConfig G l m :=
  (fun k => W.1 ⟨(m - 1) - 1 - k.val, by omega⟩,
   fun k x => (W.2 ⟨m - 1 - k.val, by omega⟩ x)⁻¹)

/-- `reflectInterior` preserves the normalized product Haar probability measure
`slabInteriorPrior G l m`. -/
theorem measurePreserving_reflectInterior (G : YM.Gauge) (l : YM.Lattice.Side) (m : ℕ) :
    MeasurePreserving (reflectInterior (G := G) (l := l) (m := m))
      (slabInteriorPrior G l m) (slabInteriorPrior G l m) := by
  unfold slabInteriorPrior reflectInterior
  let eSp : Equiv.Perm (Fin (m - 1)) :=
    { toFun := fun k => ⟨(m - 1) - 1 - k.val, by omega⟩
      invFun := fun k => ⟨(m - 1) - 1 - k.val, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp only; omega)
      right_inv := fun k => Fin.ext (by dsimp only; omega) }
  have h1 : MeasurePreserving
      (fun f : Fin (m - 1) → SpatialSliceConfig G l => fun k => f (eSp k))
      (Measure.pi fun _ : Fin (m - 1) => spatialPrior G l)
      (Measure.pi fun _ : Fin (m - 1) => spatialPrior G l) := by
    have hm := measurePreserving_piCongrLeft (fun _ : Fin (m - 1) => spatialPrior G l) eSp.symm
    convert hm using 1
    funext f k
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  let eTm : Equiv.Perm (Fin m) :=
    { toFun := fun k => ⟨m - 1 - k.val, by omega⟩
      invFun := fun k => ⟨m - 1 - k.val, by omega⟩
      left_inv := fun k => Fin.ext (by dsimp only; omega)
      right_inv := fun k => Fin.ext (by dsimp only; omega) }
  have h2a : MeasurePreserving
      (fun f : Fin m → SpatialSite l → G.El => fun k => f (eTm k))
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar) := by
    have hm := measurePreserving_piCongrLeft
      (fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar) eTm.symm
    convert hm using 1
    funext f k
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have h2b : MeasurePreserving
      (fun f : Fin m → SpatialSite l → G.El => fun k x => (f k x)⁻¹)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar)
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : SpatialSite l => G.probHaar) := by
    refine measurePreserving_pi _ _ (f := fun (_ : Fin m) (g : SpatialSite l → G.El) x => (g x)⁻¹)
      fun _ => measurePreserving_pi _ _ (f := fun (_ : SpatialSite l) (u : G.El) => u⁻¹)
        fun _ => G.preserve_inv
  exact h1.prod (h2b.comp h2a)

/-- **Exact Oriented OS-Adjoint Kernel Identity:**
Reflecting the anchor `o ↦ YangMills.Wilson.timeMirror o`, the window `[a, a + m] ↦ [l - (a + m), l - a]`,
and the token `v ↦ C.book.adj d YM.timeAxis v` conjugates `markedSlabKernel` and swaps its
enclosing boundary slices `U_minus ↔ U_plus`. -/
theorem markedSlabKernel_os_adjoint {g : YangMills.GaugeGroup} (C : YM.Family g.core)
    (hC : C.Makes) {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil))
    (U_minus U_plus : SpatialSliceConfig g.core (C.side N p)) :
    markedSlabKernel C N p d (C.book.adj d YM.timeAxis v)
        (YangMills.Wilson.timeMirror o) ((C.side N p).val - (a + m)) m U_plus U_minus =
      star (markedSlabKernel C N p d v o a m U_minus U_plus) := by
  let a' := (C.side N p).val - (a + m)
  have hpull_agree (W : SlabInteriorConfig g.core (C.side N p) m) :
      ∀ e : YM.Lattice.Edge (YM.Lattice.Site (C.side N p)),
        a ≤ (e.1 YM.timeAxis).val ∧ (e.1 YM.timeAxis).val ≤ a + m →
        a ≤ ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site (C.side N p))) YM.timeAxis).val ∧
          ((e.1 + (YM.Lattice.step e.2 : YM.Lattice.Site (C.side N p))) YM.timeAxis).val ≤ a + m →
        YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0
          (assembleSlab (C.side N p) a' m U_plus U_minus (reflectInterior W)) e =
        assembleSlab (C.side N p) a m U_minus U_plus W e := by
    haveI : NeZero (C.side N p).val := ⟨(C.side N p).ne_zero⟩
    haveI : Fact (1 < (C.side N p).val) :=
      ⟨by have := hw.a_pos; have := hw.m_pos; have := hw.hi_lt; omega⟩
    rintro ⟨x, μ⟩ h1 h2
    dsimp only at h1 h2
    rw [pull_mirror_timeAxis_eq_timeMirrorLinks (g := g)]
    unfold YangMills.Wilson.timeMirrorLinks assembleSlab
    dsimp only
    have hx_ne : x YM.timeAxis ≠ 0 := by
      intro h0; have : (x YM.timeAxis).val = 0 := by rw [h0, ZMod.val_zero]
      have := hw.a_pos; omega
    have hmirror_t : (YangMills.Wilson.timeMirror x YM.timeAxis).val =
        (C.side N p).val - (x YM.timeAxis).val := by
      simp only [YangMills.Wilson.timeMirror, ↓reduceIte]
      exact zmod_val_neg_of_ne_zero (x YM.timeAxis) hx_ne
    have hmirror_sp : spatialProj (YangMills.Wilson.timeMirror x) = spatialProj x := by
      funext j
      have hj : j.castSucc ≠ YM.timeAxis := by
        intro h; have := congrArg Fin.val h; simp [YM.timeAxis] at this; omega
      simp [spatialProj, YangMills.Wilson.timeMirror, hj]
    by_cases hμ : μ.val < 3
    · have hμ_ne : μ ≠ YM.timeAxis := by
        intro h; subst h; simp [YM.timeAxis] at hμ
      rw [if_neg hμ_ne, dif_pos hμ, dif_pos hμ]
      by_cases hta : (x YM.timeAxis).val = a
      · have hta' : (YangMills.Wilson.timeMirror x YM.timeAxis).val = a' + m := by
          rw [hmirror_t]; dsimp [a']; have := hw.hi_lt; omega
        have hne' : (YangMills.Wilson.timeMirror x YM.timeAxis).val ≠ a' := by
          rw [hmirror_t]; dsimp [a']; have := hw.m_pos; have := hw.hi_lt; omega
        rw [if_pos hta, if_neg hne', if_pos hta', hmirror_sp]
      · by_cases htb : (x YM.timeAxis).val = a + m
        · have htb' : (YangMills.Wilson.timeMirror x YM.timeAxis).val = a' := by
            rw [hmirror_t]; dsimp [a']; omega
          rw [if_neg hta, if_pos htb, if_pos htb', hmirror_sp]
        · have hmid : a < (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := by omega
          have hmid' : a' < (YangMills.Wilson.timeMirror x YM.timeAxis).val ∧
              (YangMills.Wilson.timeMirror x YM.timeAxis).val < a' + m := by
            rw [hmirror_t]; dsimp [a']; have := hw.hi_lt; omega
          have hne1 : (YangMills.Wilson.timeMirror x YM.timeAxis).val ≠ a' := by omega
          have hne2 : (YangMills.Wilson.timeMirror x YM.timeAxis).val ≠ a' + m := by omega
          rw [if_neg hta, if_neg htb, dif_pos hmid, if_neg hne1, if_neg hne2, dif_pos hmid',
            hmirror_sp]
          simp only [reflectInterior]
          exact congrArg (fun k => W.1 k (spatialProj x, ⟨μ.val, hμ⟩))
            (Fin.ext (by dsimp only; rw [hmirror_t]; dsimp [a']; have := hw.hi_lt; omega))
    · have hμ_t : μ = YM.timeAxis := Fin.ext (by have := μ.isLt; simp [YM.timeAxis]; omega)
      subst hμ_t
      rw [if_pos rfl, dif_neg hμ, dif_neg hμ]
      have hlt_b : (x YM.timeAxis).val < a + m := by
        by_contra hge
        have htb : (x YM.timeAxis).val = a + m := by omega
        have hs : (x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site (C.side N p))) YM.timeAxis =
            x YM.timeAxis + 1 := by
          simp [YM.Lattice.step_apply]
        have hv : ((x + (YM.Lattice.step YM.timeAxis : YM.Lattice.Site (C.side N p)))
            YM.timeAxis).val = (a + m + 1) % (C.side N p).val := by
          rw [hs, ZMod.val_add, ZMod.val_one (C.side N p).val, htb]
        have hlt1 : a + m + 1 < (C.side N p).val ∨ a + m + 1 = (C.side N p).val := by
          have := hw.hi_lt; omega
        rcases hlt1 with hlt1 | heq1
        · rw [Nat.mod_eq_of_lt hlt1] at hv; omega
        · rw [heq1, Nat.mod_self] at hv; have := hw.a_pos; omega
      have htm : a ≤ (x YM.timeAxis).val ∧ (x YM.timeAxis).val < a + m := ⟨h1.1, hlt_b⟩
      have hsub_t :
          ((YangMills.Wilson.timeMirror x - (Pi.single YM.timeAxis 1 : YM.Lattice.Site (C.side N p)))
            YM.timeAxis).val = (C.side N p).val - (x YM.timeAxis).val - 1 := by
        have hs :
            (YangMills.Wilson.timeMirror x - (Pi.single YM.timeAxis 1 : YM.Lattice.Site (C.side N p)))
              YM.timeAxis = YangMills.Wilson.timeMirror x YM.timeAxis - 1 := by simp
        rw [hs, ZMod.val_sub (by rw [hmirror_t, ZMod.val_one (C.side N p).val]; have := hw.hi_lt; omega),
          hmirror_t, ZMod.val_one (C.side N p).val]
      have hsub_sp :
          spatialProj (YangMills.Wilson.timeMirror x -
            (Pi.single YM.timeAxis 1 : YM.Lattice.Site (C.side N p))) = spatialProj x := by
        funext j
        have hj : j.castSucc ≠ YM.timeAxis := by
          intro h; have := congrArg Fin.val h; simp [YM.timeAxis] at this; omega
        simp [spatialProj, Pi.sub_apply, YangMills.Wilson.timeMirror, hj]
      have htm' : a' ≤ ((YangMills.Wilson.timeMirror x -
            (Pi.single YM.timeAxis 1 : YM.Lattice.Site (C.side N p))) YM.timeAxis).val ∧
          ((YangMills.Wilson.timeMirror x -
            (Pi.single YM.timeAxis 1 : YM.Lattice.Site (C.side N p))) YM.timeAxis).val < a' + m := by
        rw [hsub_t]; dsimp [a']; have := hw.hi_lt; omega
      rw [dif_pos htm', dif_pos htm, hsub_sp]
      dsimp only [reflectInterior]
      change ((W.2 _ (spatialProj x) : g.core.El)⁻¹)⁻¹ = W.2 _ (spatialProj x)
      rw [inv_inv]
      exact congrArg (fun k => W.2 k (spatialProj x))
        (Fin.ext (by dsimp only; rw [hsub_t]; dsimp [a']; have := hw.hi_lt; omega))
  have hpoint (W : SlabInteriorConfig g.core (C.side N p) m) :
      C.O N p (C.book.adj d YM.timeAxis v) (YangMills.Wilson.timeMirror o)
          (assembleSlab (C.side N p) a' m U_plus U_minus (reflectInterior W)) *
        (slabWeight (C.side N p) a' m (C.beta N p)
          (assembleSlab (C.side N p) a' m U_plus U_minus (reflectInterior W)) : ℂ) =
      star (C.O N p v o (assembleSlab (C.side N p) a m U_minus U_plus W) *
        (slabWeight (C.side N p) a m (C.beta N p)
          (assembleSlab (C.side N p) a m U_minus U_plus W) : ℂ)) := by
    let A' := assembleSlab (C.side N p) a' m U_plus U_minus (reflectInterior W)
    let A := assembleSlab (C.side N p) a m U_minus U_plus W
    have hO : C.O N p (C.book.adj d YM.timeAxis v) (YangMills.Wilson.timeMirror o) A' =
        star (C.O N p v o A) := by
      rw [familyO_os_adjoint_reflection C hC hfit v o A',
        ← pull_mirror_timeAxis_eq_timeMirrorLinks (g := g)]
      congr 1
      apply familyO_localOn_timeSlab C hC hfit v o
      intro e he1 he2
      exact hpull_agree W e (timeSlab_mem_window hw he he1) (timeSlab_mem_window hw he he2)
    have hW : slabWeight (C.side N p) a' m (C.beta N p) A' =
        slabWeight (C.side N p) a m (C.beta N p) A := by
      rw [← slabWeight_timeMirror_eq (C.side N p) a m (C.beta N p) hw A']
      unfold slabWeight
      rw [slabEnergy_congr_window (C.side N p) a m hw _ A (hpull_agree W)]
    rw [hO, hW, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
  unfold markedSlabKernel
  let Gfun : SlabInteriorConfig g.core (C.side N p) m → ℂ := fun W =>
    C.O N p (C.book.adj d YM.timeAxis v) (YangMills.Wilson.timeMirror o)
      (assembleSlab (C.side N p) a' m U_plus U_minus W) *
    (slabWeight (C.side N p) a' m (C.beta N p)
      (assembleSlab (C.side N p) a' m U_plus U_minus W) : ℂ)
  have hG_cont : Continuous Gfun :=
    ((C.continuousO N p d (C.book.adj d YM.timeAxis v) (YangMills.Wilson.timeMirror o)).comp
      ((continuous_assembleSlab _ _ _).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).mul
      (Complex.continuous_ofReal.comp ((continuous_slabWeight _ _ _ _).comp
        ((continuous_assembleSlab _ _ _).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)))))
  have hmp := measurePreserving_reflectInterior g.core (C.side N p) m
  have hi := integral_map (μ := slabInteriorPrior g.core (C.side N p) m)
    (φ := reflectInterior) (f := Gfun)
    hmp.aemeasurable (by rw [hmp.map_eq]; exact hG_cont.aestronglyMeasurable)
  rw [hmp.map_eq] at hi
  change ∫ W, Gfun W ∂slabInteriorPrior g.core (C.side N p) m = _
  rw [hi, Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun W => by simpa [Complex.star_def] using hpoint W)

/-- **Exact Hilbert-Space Inner-Product Adjoint Identity:**
For any continuous integral kernels `K, K_adj` on a compact second-countable probability space
satisfying `K_adj y x = star (K x y)`,
`⟪φ, integralOp μ K hK ψ⟫_ℂ = ⟪integralOp μ K_adj hK_adj φ, ψ⟫_ℂ`. -/
theorem integralOp_inner_adjoint {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [SecondCountableTopology Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K K_adj : Ω → Ω → ℂ} (hK : Continuous (Function.uncurry K))
    (hK_adj : Continuous (Function.uncurry K_adj))
    (hadj : ∀ x y, K_adj y x = star (K x y))
    (φ ψ : Lp ℂ 2 μ) :
    ⟪φ, integralOp μ K hK ψ⟫_ℂ = ⟪integralOp μ K_adj hK_adj φ, ψ⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x => ⟪φ x, integralOp μ K hK ψ x⟫_ℂ) =ᵐ[μ]
      (fun x => star (φ x) * ∫ y, K x y * ψ y ∂μ) := by
    filter_upwards [integralOp_coeFn μ K hK ψ] with x hx
    rw [hx, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rfl
  have h2 : (fun y => ⟪integralOp μ K_adj hK_adj φ y, ψ y⟫_ℂ) =ᵐ[μ]
      (fun y => star (∫ x, K_adj y x * φ x ∂μ) * ψ y) := by
    filter_upwards [integralOp_coeFn μ K_adj hK_adj φ] with y hy
    rw [hy, RCLike.inner_apply, mul_comm, ← Complex.star_def]
    rfl
  rw [integral_congr_ae h1, integral_congr_ae h2]
  simp_rw [← integral_const_mul, Complex.star_def, ← integral_conj, ← integral_mul_const]
  obtain ⟨B, hB⟩ := (isCompact_range hK.norm).bddAbove
  let C_b : ℝ := max B 0
  have hC_nn : 0 ≤ C_b := le_max_right _ _
  have hKB : ∀ x y, ‖K x y‖ ≤ C_b := fun x y => (hB ⟨(x, y), rfl⟩).trans (le_max_left _ _)
  have hφ_int : Integrable (fun x => ‖φ x‖) μ := ((Lp.memLp φ).integrable one_le_two).norm
  have hψ_int : Integrable (fun y => ‖ψ y‖) μ := ((Lp.memLp ψ).integrable one_le_two).norm
  have hprod_int : Integrable (fun p : Ω × Ω => (starRingEnd ℂ) (φ p.1) * (K p.1 p.2 * ψ p.2))
      (μ.prod μ) := by
    have hdom : Integrable (fun p : Ω × Ω => C_b * (‖φ p.1‖ * ‖ψ p.2‖)) (μ.prod μ) :=
      (hφ_int.mul_prod hψ_int).const_mul C_b
    refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst)).mul
        (hK.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)))
    · rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc
        ‖φ p.1‖ * (‖K p.1 p.2‖ * ‖ψ p.2‖)
            ≤ ‖φ p.1‖ * (C_b * ‖ψ p.2‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hKB p.1 p.2) (norm_nonneg _)) (norm_nonneg _)
        _ = C_b * (‖φ p.1‖ * ‖ψ p.2‖) := by ring
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [map_mul, hadj x y, Complex.star_def, starRingEnd_self_apply]
  ring

/-- **Exact Oriented OS-Adjoint Operator Identity for `markedSlabOp`:**
On `Lp ℂ 2 (spatialPrior G (C.side N p))`, the Hilbert-space adjoint of `markedSlabOp` at
`(v, o, [a, a + m])` is literally `markedSlabOp` at
`(C.book.adj d YM.timeAxis v, timeMirror o, [l - (a + m), l - a])`. -/
theorem markedSlabOp_adjoint_eq {g : YangMills.GaugeGroup} (C : YM.Family g.core)
    (hC : C.Makes) {N p d a m : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hw : SeamDisjointWindow (C.side N p) a m)
    (he : WindowEnclosesSlab (C.side N p) a m o (stencilRadius (C.localSection d).stencil)) :
    ContinuousLinearMap.adjoint (markedSlabOp C N p d v o a m) =
      markedSlabOp C N p d (C.book.adj d YM.timeAxis v)
        (YangMills.Wilson.timeMirror o) ((C.side N p).val - (a + m)) m := by
  apply ContinuousLinearMap.ext
  intro φ
  apply ext_inner_right ℂ
  intro ψ
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact integralOp_inner_adjoint (spatialPrior g.core (C.side N p))
    (continuous_markedSlabKernel C N p d v o a m)
    (continuous_markedSlabKernel C N p d (C.book.adj d YM.timeAxis v)
      (YangMills.Wilson.timeMirror o) ((C.side N p).val - (a + m)) m)
    (fun U1 U2 => markedSlabKernel_os_adjoint C hC hfit v o hw he U1 U2) φ ψ

end OrientedOSAdjoint

-- ============================================================================
-- Section 5: Explicit Axiom Audit
-- ============================================================================

#print axioms familyO_on_assembleSlab_eq
#print axioms energy_eq_slabEnergy_add_exteriorEnergy
#print axioms bare_eq_slabWeight_mul_exteriorWeight
#print axioms slabEnergy_on_assembleSlab_eq
#print axioms slabEnergy_gauge
#print axioms slabEnergy_timeMirror_eq
#print axioms markedSlabKernel_eq_mesh_mul_bare
#print axioms markedSlabKernel_norm_le_unmarked
#print axioms continuous_markedSlabKernel
#print axioms markedSlabKernel_gaugeInvariant
#print axioms integralOp_norm_le
#print axioms markedSlabOp_norm_le
#print axioms grade4MagCurvSqSlabOp
#print axioms markedSlabKernel_os_adjoint
#print axioms integralOp_inner_adjoint
#print axioms markedSlabOp_adjoint_eq

end NovemberBridge
