import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import YM.Source.Construction
import YM.Extraction.LatticeFamily
import YM.UVNext.FREE_STRESS_CERTIFICATE.Planes
import YangMills.PerturbativeMatching.NativeLattice
import YangMills.WilsonProof.WilsonBridge
import NovemberBridge.WilsonLawCorrespondence

/-!
# Microscopic Field Dictionary for Pinned November `Family.O`

This module extracts the exact microscopic insertion formula, coefficient and mesh factors,
orientation / translation / Euclidean time-reflection maps, support classification, and
finite-Wilson moment identity for concrete low-grade scalar and curvature tokens of
`YM.Family.O` in the pinned November submission (`OpenAI-YM-20261104` @ `c1bb5a5566`).

## Exact Source Declarations Cited
- Native cylinder insertion: `YM.Family.O` (`YM/Source/Construction.lean`),
  `YM.Source.TransferData.cylinder`, `YM.Source.initial` (`YM/Source/Insertion.lean`),
  `YM.Source.SectionData.places`, `YM.Source.SectionData.evaluate`,
  `YM.Source.SectionData.footprint`, `YM.Source.SectionData.Sound` (`YM/Source/Local.lean`),
  `YM.Labels.Frame.scaled` (`YM/Labels/Reference.lean`).
- Bare-stencil inverse calibration: `YM.RGComparison.Core16.Descent.fieldLabel` and
  `field_label_correct` (`YM/RGComparison/Core16/Insertions.lean`).
- Public Wilson wrapper: `YM.Family.seen` (`YM/Extraction/LatticeFamily.lean`) and
  `YangMills.PerturbativeMatching.wilsonFamily`
  (`YangMills/PerturbativeMatching/NativeLattice.lean`).
- Orientation, translation, and reflection: `YM.timeAxis` (`= Fin.last 3`),
  `YM.Signed.mirror` (`YM/Space/Index.lean`), `YM.Lattice.affine`, `YM.Lattice.pull`,
  `YM.Lattice.translate` (`YM/Lattice/Path.lean`), `YM.Family.translation`,
  `YM.Family.rotated`, `YM.Family.reality` (`YM/Source/Construction.lean`),
  `YM.Register.adj` (`YM/Euclid/Register.lean`), and `YangMills.Wilson.timeMirror`,
  `YangMills.Wilson.timeMirrorLinks` (`YangMills/LatticeFields.lean`).
- Concrete `d = 4` curvature-squared token: `YM.UVNext.FreeStress.ff` / `bond`
  (`YM/UVNext/FREE_STRESS_CERTIFICATE/Couplings.lean`, `Planes.lean`).

## Main Proved Results
1. **Section 1 — Native Insertion Formula & Mesh/Threshold/Calibration Factors:**
   - `familyO_unfold`: literal expansion of `C.O N p v o U` showing the engineering factor
     `((C.S.a N : ℂ) ^ d)⁻¹`, threshold scaling `(C.labels.level d).scaled (threshold N)⁻¹`,
     inverse terminal map `(C.factory d N p).terminal.symm v`, and `(C.localSection d).places`.
   - `wilsonFamily_insertion_eq_familyO`: exact identity with `(YangMills.wilsonFamily C).insertion`.
   - `familyO_bare_stencil_recovery`: exact cancellation via `fieldLabel`.
   - `familyO_bounded_continuous_gaugeInvariant`: boundedness, continuity, and gauge invariance.
2. **Section 2 — Orientation (`YM.timeAxis = Fin.last 3`), Translation, and Time-Reflection:**
   - `affine_mirror_timeAxis_eq_timeMirror` and `pull_mirror_timeAxis_eq_timeMirrorLinks`:
     exact identification of November's `Signed.mirror YM.timeAxis` pullback with
     `YangMills.Wilson.timeMirror` and `timeMirrorLinks` (spatial links reflected without
     inversion; temporal links inverted and base-shifted by `-step YM.timeAxis`).
   - `familyO_translation` and `familyO_os_adjoint_reflection`: exact translation and
     OS-adjoint reflection identities on `Family.O`.
3. **Section 3 — Concrete Low-Grade Tokens (Grade-0 Scalar Unit vs. `d = 4` Magnetic `F_{01}^2`):**
   - `familyO_refUnit_eq_one` and `gradeZero_every_token_constant`: every `d = 0` token (and
     every `C.refUnit d`) yields a literally constant observable `c • 1`.
   - `magCurvSqLabel G := YM.UVNext.FreeStress.ff G 4 le_rfl 0 1 0 1`: concrete real,
     gauge-invariant, engineering-weight-4 (`read_scaleJet_magCurvSq`) magnetic
     curvature-squared token.
   - `familyO_magCurvSq_nonconstant`: whenever `Nontrivial G.Color` (e.g. `G.Simple`),
     `C.Makes`, and `C.ref 4 ≤ N`, the corresponding `Family.O` insertion is strictly
     non-constant on the finite Wilson space `YM.Wilson.Config G (C.side N p)`.
4. **Section 4 — Support Classification & Exact Spatial-Slice Obstruction:**
   - `footprint_subset_timeSlab`: `(C.localSection d).footprint o` is contained in the
     symmetric closed time slab `timeSlab o R_d` of half-thickness `R_d = stencilRadius`,
     making `C.O N p v o` a bounded, gauge-invariant, symmetric thick-slab observable
     (`LocalOn (timeSlab o R_d) (C.O N p v o)`).
   - `sound_nonconstant_implies_positive_time_radius` &
     `not_footprint_subset_spatialSlice_of_nonconstant`: **Exact Spatial-Slice Obstruction** —
     because `SectionData.Sound.stable` enforces full 4D hyperoctahedral (`Signed`) symmetry
     of `(C.localSection d).stencil`, ANY non-constant `Family.O N p v o` (and in particular
     the purely spatial magnetic curvature-squared token `magCurvSqLabel` at `d = 4`) has
     `1 ≤ R_d` and footprint sites strictly outside `spatialSlice o` at both `+R_d` and `-R_d`
     along `YM.timeAxis` (spanning at least `2 R_d + 1 ≥ 3` time slices).
5. **Section 5 — Literal Finite-Wilson Identity on MLX2's `CanonicalSU2Wilson`:**
   - `familyO_canonical_moment_eq` and `familyO_canonical_finiteProduct_moment_eq`:
     exact Bochner-integral pullback of `Family.O` expectations and finite token products
     from `YM.Wilson.law NovSUtwo (C.side N p) (C.beta N p)` to
     `MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure`.

`what_it_does_not_establish`:
  - Leaves the general marked-transfer / temporal-seam theorem on the isotropic torus to a
    separate unit.
  - Uses no spectral, simplicity-free continuum, or phase-selection assumptions beyond the
    explicit finite-volume hypotheses stated in each theorem (`scope: "exploratory_research"`).
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set Filter
open scoped BigOperators Topology ComplexConjugate
open YM YM.Lattice YM.Wilson YM.Source YM.Labels
open MathIR.YM.CanonicalSU2Wilson

-- ============================================================================
-- Section 1: Native Insertion Formula & Coefficient / Mesh Factors
-- ============================================================================

section NativeFormula

variable {G : YM.Gauge} (C : YM.Family G)

/-- Literal expansion of November's `YM.Family.O N p v o U`, exposing the engineering mesh
factor `((C.S.a N : ℂ) ^ d)⁻¹`, the clock-threshold grade rescaling
`(C.labels.level d).scaled (C.path.levels.clock.threshold N)⁻¹`, the inverse RG readout
calibration `(C.factory d N p).terminal.symm v`, and the placed local stencil
`(C.localSection d).places`. -/
theorem familyO_unfold (N p d : ℕ) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p)) (U : YM.Wilson.Config G (C.side N p)) :
    C.O N p v o U =
      ((C.S.a N : ℂ) ^ d)⁻¹ *
        (C.localSection d).places
          ((C.labels.level d).scaled (C.path.levels.clock.threshold N)⁻¹
            ((C.factory d N p).terminal.symm v))
          o U := by
  rfl

/-- Explicit mesh denominator identity for the engineering prefactor `((C.S.a N : ℂ) ^ d)⁻¹`. -/
theorem familyO_mesh_factor_eq (N d : ℕ) :
    ((C.S.a N : ℂ) ^ d)⁻¹ = ((C.S.denominator N).val : ℂ) ^ d := by
  have ha : (C.S.a N : ℂ) = (((C.S.denominator N).val : ℂ))⁻¹ := by
    simp [YM.Schedule.a]
  rw [ha, inv_pow, inv_inv]

/-- Public `YangMills.wilsonFamily` insertion is definitionally `YM.Family.O`. -/
theorem wilsonFamily_insertion_eq_familyO {g : YangMills.GaugeGroup} (Cg : YM.Family g.core)
    (N p : ℕ) (t : Cg.book.Token) (o : YM.Lattice.Site (Cg.side N p))
    (U : YM.Wilson.Config g.core (Cg.side N p)) :
    (YangMills.wilsonFamily Cg).insertion N p t o U = Cg.O N p t.2 o U :=
  rfl

/-- Bare-stencil calibrated coefficient vector (matching `YM.RGComparison.Core16.Descent.fieldLabel`),
which cancels `a_N^{-d}`, `threshold^{-grade}`, and `terminal.symm`. -/
def bareStencilLabel {G : YM.Gauge} (C : YM.Family G) (N p : ℕ) {d : ℕ} (w : C.label d) :
    C.label d :=
  (C.factory d N p).terminal
    (((C.S.a N : ℂ) ^ d) • (C.labels.level d).scaled (C.path.levels.clock.threshold N) w)

/-- Exact recovery of the bare placed stencil `(C.localSection d).places w o U` by applying
`bareStencilLabel` (cancelling `a_N^{-d}`, `threshold^{-grade}`, and `terminal.symm`). -/
theorem familyO_bare_stencil_recovery (N p d : ℕ) (w : C.label d)
    (o : YM.Lattice.Site (C.side N p)) (U : YM.Wilson.Config G (C.side N p)) :
    C.O N p (bareStencilLabel C N p w) o U =
      (C.localSection d).places w o U := by
  let F := C.labels.level d
  let r := C.path.levels.clock.threshold N
  have hr : 0 < r := (C.path.levels.budget N).threshold_pos
  have ha : ((C.S.a N : ℂ) ^ d) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (C.S.a_pos N).ne')
  have hsc : F.scaled r⁻¹ (F.scaled r w) = w := by
    have h := F.scaled_inv (inv_pos.mpr hr).ne' w
    rwa [inv_inv] at h
  rw [familyO_unfold, bareStencilLabel, LinearEquiv.symm_apply_apply, map_smul]
  change ((C.S.a N : ℂ) ^ d)⁻¹ *
      (C.localSection d).places (((C.S.a N : ℂ) ^ d) • (F.scaled r⁻¹ (F.scaled r w))) o U = _
  rw [hsc, YM.Source.SectionData.places]
  have hlin := congrFun ((C.localSection d).eval_linear.map_smul ((C.S.a N : ℂ) ^ d) w)
    (YM.Lattice.expandAt o U)
  rw [hlin, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ha]
  rfl

/-- Every `Family.O N p v o` is continuous, gauge-invariant (under `C.Makes`), and uniformly
bounded on the compact finite-volume Wilson configuration space. -/
theorem familyO_bounded_continuous_gaugeInvariant (hC : C.Makes) (N p d : ℕ)
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) :
    Continuous (C.O N p v o) ∧
      YM.Lattice.GaugeInvariant (C.O N p v o) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ U : YM.Wilson.Config G (C.side N p), ‖C.O N p v o U‖ ≤ M := by
  refine ⟨C.continuousO N p d v o, C.invariant hC N p d v o, ?_⟩
  obtain ⟨b, hb⟩ := (isCompact_range (C.continuousO N p d v o).norm).bddAbove
  exact ⟨max b 0, le_max_right _ _, fun U => (hb ⟨U, rfl⟩).trans (le_max_left _ _)⟩

end NativeFormula

-- ============================================================================
-- Section 2: Orientation (`YM.timeAxis = Fin.last 3`), Translation & Reflection
-- ============================================================================

section OrientationAndReflection

/-- November's Euclidean time axis is literally axis `3 : Fin 4` (`Fin.last 3`). -/
theorem timeAxis_eq_three : YM.timeAxis = (3 : Fin 4) := rfl

/-- On torus sites, `YM.Lattice.affine (YM.Signed.mirror YM.timeAxis) 0` coincides literally
with `YangMills.Wilson.timeMirror`. -/
theorem affine_mirror_timeAxis_eq_timeMirror {l : YM.Lattice.Side} (o : YM.Lattice.Site l) :
    YM.Lattice.affine (YM.Signed.mirror YM.timeAxis) 0 o =
      YangMills.Wilson.timeMirror o := by
  funext i
  simp only [YM.Lattice.affine, add_zero, YM.Signed.act, YM.Signed.mirror,
    Equiv.refl_symm, Equiv.refl_apply, YangMills.Wilson.timeMirror, decide_eq_true_eq]
  by_cases hi : i = YM.timeAxis
  · subst hi; simp
  · have hne : YM.timeAxis ≠ i := Ne.symm hi
    simp [hi, hne]

/-- On link configurations, `YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0` coincides
literally with `YangMills.Wilson.timeMirrorLinks`: spatial links (`e.2 ≠ timeAxis`) are
reflected without inversion, while temporal links (`e.2 = timeAxis`) are inverted and
base-shifted by `-step YM.timeAxis`. -/
theorem pull_mirror_timeAxis_eq_timeMirrorLinks {g : YangMills.GaugeGroup} {l : YM.Lattice.Side}
    (U : YM.Wilson.Config g.core l) :
    YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0 U =
      YangMills.Wilson.timeMirrorLinks (g := g) U := by
  funext ⟨x, μ⟩
  simp only [YM.Lattice.pull, YM.Lattice.posDir, YM.Lattice.Step.rotate,
    YM.Lattice.Step.read, YM.Lattice.Step.used, YangMills.Wilson.timeMirrorLinks]
  rw [affine_mirror_timeAxis_eq_timeMirror]
  simp only [YM.Signed.mirror, Equiv.refl_apply, Bool.false_xor]
  by_cases hμ : μ = YM.timeAxis
  · subst hμ
    simp only [decide_true, ↓reduceIte, YM.Lattice.step]
    rfl
  · have hne : YM.timeAxis ≠ μ := Ne.symm hμ
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, hμ]

/-- Exact lattice translation law for `Family.O`. -/
theorem familyO_translation {G : YM.Gauge} (C : YM.Family G) (N p d : ℕ)
    (v : C.label d) (o b : YM.Lattice.Site (C.side N p))
    (U : YM.Wilson.Config G (C.side N p)) :
    C.O N p v o (YM.Lattice.translate b U) = C.O N p v (o + b) U :=
  C.translation o b v U

/-- Exact Osterwalder–Schrader reflection-adjoint law for `Family.O` along `YM.timeAxis`,
combining `YM.Family.rotated` (`YM/Source/Construction.lean:87`) and `YM.Family.reality`
(`YM/Source/Construction.lean:73`) with `YM.Register.adj` (`YM/Euclid/Register.lean:73`). -/
theorem familyO_os_adjoint_reflection {g : YangMills.GaugeGroup} (C : YM.Family g.core)
    (hC : C.Makes) {N p d : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p)) (U : YM.Wilson.Config g.core (C.side N p)) :
    C.O N p (C.book.adj d YM.timeAxis v) (YangMills.Wilson.timeMirror o) U =
      star (C.O N p v o (YangMills.Wilson.timeMirrorLinks (g := g) U)) := by
  rw [← affine_mirror_timeAxis_eq_timeMirror, ← pull_mirror_timeAxis_eq_timeMirrorLinks]
  change C.O N p ((C.labels.level d).act (YM.Signed.mirror YM.timeAxis).ortho (star v))
      (YM.Lattice.affine (YM.Signed.mirror YM.timeAxis) 0 o) U = _
  rw [C.rotated hC hfit (star v) (YM.Signed.mirror YM.timeAxis) o 0 U,
    C.reality hC hfit v o (YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0 U)]

set_option maxHeartbeats 1500000 in
/-- The exact reflected public token word reads the product of the native
future marks and their conjugate reflections on the same Wilson law. The
sites are supplied as mirror pairs at the current cutoff. -/
theorem wilsonFamily_reflected_word_moment_eq {g : YangMills.GaugeGroup}
    (C : YM.Family g.core) (hC : C.Makes) (N m : ℕ) {n : ℕ}
    (v : Fin n → C.book.Token) (x y : Fin n → YM.Lattice.Site (C.side N m))
    (hfit : ∀ i, C.ref (v i).1 ≤ N) :
    (YangMills.wilsonFamily C).finiteMoment N m
      (Fin.addCases (m := n) (n := n) (motive := fun _ => C.book.Token)
        (fun i => C.book.reflectedToken YM.timeAxis (v i.rev)) v)
      (Fin.addCases (m := n) (n := n) (motive := fun _ => YM.Lattice.Site (C.side N m))
        (fun i => YangMills.Wilson.timeMirror (x i.rev)) y) =
      ∫ U : YM.Wilson.Config g.core (C.side N m), (∏ i, star (C.O N m (v i).2 (x i) (YangMills.Wilson.timeMirrorLinks (g := g) U))) *
        (∏ i, C.O N m (v i).2 (y i) U) ∂(YM.Wilson.law g.core (C.side N m) (C.beta N m)) := by
  let t : Fin (n + n) → C.book.Token :=
    Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i.rev)) v
  let z : Fin (n + n) → YM.Lattice.Site (C.side N m) :=
    Fin.addCases (fun i => YangMills.Wilson.timeMirror (x i.rev)) y
  let f (U : YM.Wilson.Config g.core (C.side N m)) (i : Fin (n + n)) :=
    C.seen (t i) (z i) U
  let left (U : YM.Wilson.Config g.core (C.side N m)) (i : Fin n) :=
    star (C.O N m (v i).2 (x i) (YangMills.Wilson.timeMirrorLinks (g := g) U))
  let right (U : YM.Wilson.Config g.core (C.side N m)) (i : Fin n) :=
    C.O N m (v i).2 (y i) U
  have hleft (U : YM.Wilson.Config g.core (C.side N m)) (i : Fin n) :
      f U (Fin.castAdd n i) = left U i.rev := by
    have ht : t (Fin.castAdd n i) = C.book.reflectedToken YM.timeAxis (v i.rev) :=
      Fin.addCases_left i
    have hz : z (Fin.castAdd n i) = YangMills.Wilson.timeMirror (x i.rev) :=
      Fin.addCases_left i
    dsimp only [f, left]
    rw [ht, hz]
    exact familyO_os_adjoint_reflection C hC (hfit i.rev) (v i.rev).2 (x i.rev) U
  have hright (U : YM.Wilson.Config g.core (C.side N m)) (i : Fin n) :
      f U (Fin.natAdd n i) = right U i := by
    have ht : t (Fin.natAdd n i) = v i := Fin.addCases_right i
    have hz : z (Fin.natAdd n i) = y i := Fin.addCases_right i
    dsimp only [f, right]
    rw [ht, hz]
    rfl
  have hprod (U : YM.Wilson.Config g.core (C.side N m)) :
      (∏ i, f U i) = (∏ i, left U i) * ∏ i, right U i := by
    rw [Fin.prod_univ_add]
    have hrev (a : Fin n → ℂ) : (∏ i : Fin n, a i.rev) = ∏ i, a i :=
      Equiv.prod_comp Fin.revPerm a
    have hl : (∏ i, f U (Fin.castAdd n i)) = ∏ i : Fin n, left U i.rev :=
      Finset.prod_congr rfl fun i _ => hleft U i
    have hr : (∏ i, f U (Fin.natAdd n i)) = ∏ i, right U i :=
      Finset.prod_congr rfl fun i _ => hright U i
    rw [hl, hrev, hr]
  rw [YangMills.moment_eq, C.num]
  exact integral_congr_ae (Filter.Eventually.of_forall hprod)

end OrientationAndReflection

-- ============================================================================
-- Section 3: Concrete Low-Grade Tokens (Grade-0 Unit vs. d = 4 Curvature F_{01}^2)
-- ============================================================================

section ConcreteTokens

/-- The reference unit token `C.refUnit d` produces the literal constant `1` on the finite
Wilson space (`YM.Family.constant`). -/
theorem familyO_refUnit_eq_one {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d : ℕ} (hfit : C.ref d ≤ N) (o : YM.Lattice.Site (C.side N p))
    (U : YM.Wilson.Config G (C.side N p)) :
    C.O N p (C.refUnit d) o U = 1 :=
  congrFun (C.constant hC d hfit o) U

/-- At engineering weight `d = 0`, every `Frame G 0` has `extra = 0` (1-dimensional, spanned
solely by `unit G 0`), because any `i ≠ 0` has `0 < (F.grades i).2 ≤ (F.grades i).1 ≤ 0`. -/
theorem gradeZero_frame_extra_eq_zero {G : YM.Gauge} (F : YM.Labels.Frame G 0) :
    F.extra = 0 := by
  by_contra hne
  have hlt : 1 < F.extra + 1 := by omega
  let i : F.Index := ⟨1, hlt⟩
  have hi0 : i ≠ 0 := by
    intro h
    have hval : i.val = (0 : F.Index).val := congrArg Fin.val h
    have hi1 : i.val = 1 := rfl
    have hz : (0 : F.Index).val = 0 := rfl
    omega
  have hpos : 0 < (F.grades i).2 := F.factors_pos i hi0
  have hbound : (F.grades i).1 ≤ 0 := F.bound i
  have hpure : F.basis i ∈ YM.Labels.Grade (F.grades i) := F.pure i
  have hne0 : (F.basis i).val ≠ 0 := by
    intro hz
    exact F.basis.ne_zero i (Subtype.ext hz)
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hne0
  have hwm : Finsupp.weight YM.Labels.bidegree m = F.grades i :=
    hpure (MvPolynomial.mem_support_iff.mp hm)
  have hple : (F.grades i).2 ≤ (F.grades i).1 := by
    have h1 := YM.Labels.power_le m
    have h2 := YM.Labels.weight_slot m
    rw [hwm] at h1 h2
    have hfst : (F.grades i).1 = YM.Labels.height m := congrArg Prod.fst h2
    rw [hfst]
    exact h1
  omega

/-- Every grade-0 token `v : C.label 0` in `Family.O` is a scalar multiple of the constant
function `1` (trivially bounded, gauge-invariant, and supported on `∅`). -/
theorem gradeZero_every_token_constant {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p : ℕ} (hfit : C.ref 0 ≤ N) (v : C.label 0)
    (o : YM.Lattice.Site (C.side N p)) (U : YM.Wilson.Config G (C.side N p)) :
    C.O N p v o U = v 0 := by
  have hex : (C.labels.level 0).extra = 0 := gradeZero_frame_extra_eq_zero (C.labels.level 0)
  have hv : v = v 0 • C.refUnit 0 := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst hi
    simp [YM.Family.refUnit, YM.Source.unitVec, YM.Labels.Frame.e0]
  conv_lhs => rw [hv]
  have hlin := congrFun ((C.linearO N p 0 o).map_smul (v 0) (C.refUnit 0)) U
  rw [hlin, Pi.smul_apply, familyO_refUnit_eq_one C hC hfit o U, smul_eq_mul, mul_one]

/-- Concrete low-grade (`d = 4`) purely spatial magnetic curvature-squared token
`⟨F_{01}, F_{01}⟩_𝔤` in `YM.Labels.Label G 4`, defined directly from
`YM.UVNext.FreeStress.ff G 4 le_rfl 0 1 0 1`. -/
def magCurvSqLabel (G : YM.Gauge) : YM.Labels.Label G 4 :=
  YM.UVNext.FreeStress.ff G 4 le_rfl 0 1 0 1

/-- `magCurvSqLabel G` is real under `YM.Labels.realBar`. -/
theorem magCurvSqLabel_real (G : YM.Gauge) :
    YM.Labels.realBar (magCurvSqLabel G) = magCurvSqLabel G :=
  YM.UVNext.FreeStress.bond_real
    (YM.UVNext.FreeStress.initialPlace 0 1)
    (YM.UVNext.FreeStress.initialPlace 0 1) le_rfl

/-- Under radial scaling `scaleJet J h`, `magCurvSqLabel G` scales homogeneously by `h ^ 4`
(engineering weight `4`). -/
theorem read_scaleJet_magCurvSq (G : YM.Gauge) (J : YM.Labels.Jet G) (h : ℝ) :
    YM.Labels.read (YM.Source.scaleJet J h) (magCurvSqLabel G).val =
      (h : ℂ) ^ 4 * YM.Labels.read J (magCurvSqLabel G).val := by
  change YM.Labels.read (YM.Source.scaleJet J h)
      (YM.UVNext.FreeStress.tape (G := G) (YM.UVNext.FreeStress.initialPlace 0 1)
        (YM.UVNext.FreeStress.initialPlace 0 1)) =
    (h : ℂ) ^ 4 * YM.Labels.read J
      (YM.UVNext.FreeStress.tape (G := G) (YM.UVNext.FreeStress.initialPlace 0 1)
        (YM.UVNext.FreeStress.initialPlace 0 1))
  rw [YM.UVNext.FreeStress.eval_tape, YM.UVNext.FreeStress.eval_tape]
  have hsc : YM.Source.scaleJet J h 0 = (h ^ 2) • J 0 := rfl
  rw [hsc, map_smul, real_inner_smul_left, real_inner_smul_right]
  push_cast
  ring

/-- Whenever `Nontrivial G.Color` (for example any `G.Simple` such as `SU(2)`), the concrete
magnetic curvature-squared label `magCurvSqLabel G` evaluates non-trivially on an explicit
radial jet `J`. -/
theorem magCurvSqLabel_nontrivial_eval (G : YM.Gauge) [Nontrivial G.Color] :
    ∃ J : YM.Labels.Jet G, YM.Labels.read J (magCurvSqLabel G).val ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_ne (0 : G.Color)
  -- Construct a pure-`01` radial linear potential `A_0(x) = x_1 • c`, `A_1(x) = -x_0 • c`,
  -- `A_2 = A_3 = 0`, which satisfies `∑_i x_i A_i(x) = x_0 x_1 c - x_1 x_0 c = 0` and has
  -- curl `F_{01} = ∂_0 A_1 - ∂_1 A_0 = -2 • c ≠ 0`.
  let lin (i : YM.Axis) : YM.Tensor.T YM.E4 G.Color 1 :=
    if i = 0 then
      ContinuousMultilinearMap.mkPiAlgebraFin ℝ 1 ℝ |>.compContinuousLinearMap
        (fun _ => EuclideanSpace.proj 1) |>.smulRight c
    else if i = 1 then
      ContinuousMultilinearMap.mkPiAlgebraFin ℝ 1 ℝ |>.compContinuousLinearMap
        (fun _ => EuclideanSpace.proj 0) |>.smulRight (-c)
    else 0
  have hrad : lin ∈ YM.Labels.radial G 0 := by
    refine ⟨fun i x s => ?_, fun z => ?_⟩
    · have hs : x ∘ s = x := funext fun k => congrArg x (Fin.ext (by omega))
      rw [hs]
    · simp only [YM.Tensor.diagonal, lin, Fin.sum_univ_four]
      have h20 : (2 : YM.Axis) ≠ 0 := by decide
      have h21 : (2 : YM.Axis) ≠ 1 := by decide
      have h30 : (3 : YM.Axis) ≠ 0 := by decide
      have h31 : (3 : YM.Axis) ≠ 1 := by decide
      simp [h20, h21, h30, h31, smul_smul, mul_comm, smul_neg]
  let A0 : YM.Labels.Taylor G 0 := ⟨lin, hrad⟩
  let J : YM.Labels.Jet G := fun j => if hj : j = 0 then hj ▸ A0 else 0
  refine ⟨J, ?_⟩
  change YM.Labels.read J
    (YM.UVNext.FreeStress.tape (G := G) (YM.UVNext.FreeStress.initialPlace 0 1)
      (YM.UVNext.FreeStress.initialPlace 0 1)) ≠ 0
  rw [YM.UVNext.FreeStress.eval_tape]
  have hcomp : YM.UVNext.FreeStress.component (YM.UVNext.FreeStress.initialPlace 0 1) (J 0) =
      (-2 : ℝ) • c := by
    change YM.Maxwell.takeCurl A0 0 1 (YM.basis ∘ Fin.elim0) = (-2 : ℝ) • c
    unfold YM.Maxwell.takeCurl
    have h10 : (1 : YM.Axis) ≠ 0 := by decide
    simp only [A0, lin, ↓reduceIte, h10, Nat.zero_add, Nat.cast_one, one_smul,
      sub_apply, ContinuousMultilinearMap.curryLeft_apply,
      ContinuousMultilinearMap.smulRight_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, Fin.cons_zero]
    change ((YM.basis (0 : YM.Axis) 0 : ℝ) • (-c)) - ((YM.basis (1 : YM.Axis) 1 : ℝ) • c) =
      (-2 : ℝ) • c
    simp only [YM.basis, PiLp.single_apply, ↓reduceIte, one_smul]
    rw [sub_eq_add_neg, ← two_smul ℝ (-c), smul_neg, neg_smul]
  rw [hcomp, real_inner_self_eq_norm_sq, Complex.ofReal_ne_zero]
  have hnorm : ‖(-2 : ℝ) • c‖ ≠ 0 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hc)
  exact pow_ne_zero 2 hnorm

/-- The calibrated coefficient vector in `C.label 4` whose `Family.O` insertion recovers the
bare placed stencil of `magCurvSqLabel G`. -/
def bareMagCurvSqCoeff {G : YM.Gauge} (C : YM.Family G) (N p : ℕ) : C.label 4 :=
  bareStencilLabel C N p ((C.labels.level 4).coords (magCurvSqLabel G))

/-- On any finite torus satisfying `C.Makes` and `C.ref 4 ≤ N`, the concrete `d = 4` magnetic
curvature-squared insertion `C.O N p (bareMagCurvSqCoeff C N p) o` is **strictly non-constant**
on `YM.Wilson.Config G (C.side N p)` whenever `Nontrivial G.Color`. -/
theorem familyO_magCurvSq_nonconstant {G : YM.Gauge} [Nontrivial G.Color] (C : YM.Family G)
    (hC : C.Makes) {N p : ℕ} (hfit : C.ref 4 ≤ N) (o : YM.Lattice.Site (C.side N p)) :
    ∃ U V : YM.Wilson.Config G (C.side N p),
      C.O N p (bareMagCurvSqCoeff C N p) o U ≠ C.O N p (bareMagCurvSqCoeff C N p) o V := by
  by_contra hconst
  push Not at hconst
  obtain ⟨J, hJ⟩ := magCurvSqLabel_nontrivial_eval G
  let w : C.label 4 := (C.labels.level 4).coords (magCurvSqLabel G)
  have hplaces_const : ∀ U V : YM.Wilson.Config G (C.side N p),
      (C.localSection 4).places w o U = (C.localSection 4).places w o V := by
    intro U V
    rw [← familyO_bare_stencil_recovery C N p 4 w o U,
      ← familyO_bare_stencil_recovery C N p 4 w o V]
    exact hconst U V
  -- On the nonwrapping stencil (guaranteed by `hC.places 4 N p hfit`), `expandAt o (testLinks ...)`
  -- agrees with `C.params.links 4 J h` on every edge inside `(C.localSection 4).stencil`.
  have hagree (h : ℝ) :
      YM.Lattice.Agrees ((C.localSection 4).stencil : Set YM.Lattice.Cover)
        (YM.Lattice.expandAt o (C.params.testLinks 4 o J h))
        (C.params.links 4 J h) := by
    intro e he1 _
    unfold YM.Lattice.expandAt YM.Source.Hol.testLinks
    have hbound : ∀ i : YM.Axis,
        -(C.side N p).val < 2 * (e.1 i : ℤ) ∧ 2 * (e.1 i : ℤ) ≤ (C.side N p).val := by
      intro i
      have hp := hC.places 4 N p hfit e.1 he1 i
      omega
    have hlift : YM.Lattice.lift (YM.Lattice.wrap (C.side N p) e.1 + o - o) = e.1 := by
      rw [add_sub_cancel_right]
      exact YM.Lattice.lift_eq_iff.mpr ⟨rfl, hbound⟩
    rw [hlift]
  have heval_eq (h : ℝ) :
      (C.localSection 4).evaluate w (C.params.links 4 J h) =
        (C.localSection 4).places w o (C.params.testLinks 4 o J h) := by
    unfold YM.Source.SectionData.places
    exact ((C.localSection 4).cylinder_local w _ _ (hagree h)).symm
  have hf_const : (fun h : ℝ => (C.localSection 4).evaluate w (C.params.links 4 J h)) =
      fun _ => (C.localSection 4).places w o (C.params.testLinks 4 o J 0) := by
    funext h
    rw [heval_eq h]
    exact hplaces_const _ _
  have hproj := (hC.sections 4).projects w J
  have hderiv4 : iteratedDeriv 4 (fun h : ℝ => (C.localSection 4).evaluate w (C.params.links 4 J h)) 0 =
      iteratedDeriv 4 (fun h : ℝ => YM.Labels.read (YM.Source.scaleJet J h)
        ((C.labels.level 4).coords.symm w).val) 0 := hproj.2.2 4 le_rfl
  rw [hf_const, iteratedDeriv_const, if_neg (by decide : (4 : ℕ) ≠ 0)] at hderiv4
  have hlhs : (0 : ℂ) =
      iteratedDeriv 4 (fun h : ℝ => (h : ℂ) ^ 4 * YM.Labels.read J (magCurvSqLabel G).val) 0 := by
    simpa only [w, LinearEquiv.symm_apply_apply, read_scaleJet_magCurvSq G J] using hderiv4
  have hmul : (fun h : ℝ => (h : ℂ) ^ 4 * YM.Labels.read J (magCurvSqLabel G).val) =
      YM.Labels.read J (magCurvSqLabel G).val • (fun h : ℝ => (h : ℂ) ^ 4) := by
    funext h; simp [smul_eq_mul, mul_comm]
  rw [hmul, iteratedDeriv_const_smul_field] at hlhs
  have hpow4 : iteratedDeriv 4 (fun h : ℝ => (h : ℂ) ^ 4) 0 = (Nat.factorial 4 : ℂ) := by
    have hd (n : ℕ) (h : ℝ) :
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ n) ((n : ℂ) * (h : ℂ) ^ (n - 1)) h := by
      have hr : HasDerivAt (fun x : ℝ => ((x ^ n : ℝ) : ℂ))
          ((((n : ℝ) * h ^ (n - 1)) : ℝ) : ℂ) h := (hasDerivAt_pow n h).ofReal_comp
      simpa only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast] using hr
    have hd1 : deriv (fun h : ℝ => (h : ℂ) ^ 4) = fun h : ℝ => (4 : ℂ) * (h : ℂ) ^ 3 := by
      funext h; simpa using (hd 4 h).deriv
    have hd2 : deriv (fun h : ℝ => (4 : ℂ) * (h : ℂ) ^ 3) = fun h : ℝ => (12 : ℂ) * (h : ℂ) ^ 2 := by
      funext h
      have hr : HasDerivAt (fun x : ℝ => (((4 : ℝ) * x ^ 3 : ℝ) : ℂ))
          ((((4 : ℝ) * ((3 : ℝ) * h ^ 2)) : ℝ) : ℂ) h :=
        ((hasDerivAt_pow 3 h).const_mul (4 : ℝ)).ofReal_comp
      have hEq : (fun x : ℝ => (((4 : ℝ) * x ^ 3 : ℝ) : ℂ)) = fun x : ℝ => (4 : ℂ) * (x : ℂ) ^ 3 := by
        funext x; push_cast; rfl
      rw [hEq] at hr
      rw [hr.deriv]; push_cast; ring
    have hd3 : deriv (fun h : ℝ => (12 : ℂ) * (h : ℂ) ^ 2) = fun h : ℝ => (24 : ℂ) * (h : ℂ) := by
      funext h
      have hr : HasDerivAt (fun x : ℝ => (((12 : ℝ) * x ^ 2 : ℝ) : ℂ))
          ((((12 : ℝ) * ((2 : ℝ) * h ^ 1)) : ℝ) : ℂ) h :=
        ((hasDerivAt_pow 2 h).const_mul (12 : ℝ)).ofReal_comp
      have hEq : (fun x : ℝ => (((12 : ℝ) * x ^ 2 : ℝ) : ℂ)) = fun x : ℝ => (12 : ℂ) * (x : ℂ) ^ 2 := by
        funext x; push_cast; rfl
      rw [hEq] at hr
      rw [hr.deriv]; push_cast; ring
    have hd4 : deriv (fun h : ℝ => (24 : ℂ) * (h : ℂ)) = fun _ : ℝ => (24 : ℂ) := by
      funext h
      have hr : HasDerivAt (fun x : ℝ => (((24 : ℝ) * x : ℝ) : ℂ))
          ((((24 : ℝ) * (1 : ℝ)) : ℝ) : ℂ) h :=
        ((hasDerivAt_id h).const_mul (24 : ℝ)).ofReal_comp
      have hEq : (fun x : ℝ => (((24 : ℝ) * x : ℝ) : ℂ)) = fun x : ℝ => (24 : ℂ) * (x : ℂ) := by
        funext x; push_cast; rfl
      rw [hEq] at hr
      rw [hr.deriv]; push_cast; ring
    rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', hd2, iteratedDeriv_succ', hd3,
      iteratedDeriv_succ', hd4, iteratedDeriv_zero]
    norm_num
  rw [hpow4, smul_eq_mul] at hlhs
  have hfac : (Nat.factorial 4 : ℂ) ≠ 0 := by norm_num
  exact hJ ((mul_eq_zero.mp hlhs.symm).resolve_right hfac)

end ConcreteTokens

-- ============================================================================
-- Section 4: Support Classification & Exact Spatial-Slice Obstruction
-- ============================================================================

section SupportClassification

/-- `ℓ^∞` half-width (radius) of a finite cover stencil `S ⊆ ℤ^4`. -/
def stencilRadius (S : Finset YM.Lattice.Cover) : ℕ :=
  S.sup fun x => Finset.univ.sup fun i : YM.Axis => (x i).natAbs

/-- Single-time spatial slice at `o YM.timeAxis` on the periodic torus `Site l`. -/
def spatialSlice {l : YM.Lattice.Side} (o : YM.Lattice.Site l) : Set (YM.Lattice.Site l) :=
  {z | z YM.timeAxis = o YM.timeAxis}

/-- Symmetric closed time slab of half-thickness `R` centered at `o YM.timeAxis` on `Site l`. -/
def timeSlab {l : YM.Lattice.Side} (o : YM.Lattice.Site l) (R : ℕ) : Set (YM.Lattice.Site l) :=
  {z | (YM.Lattice.lift (z - o) YM.timeAxis).natAbs ≤ R}

/-- If a stencil is a singleton `{0}`, then `UsedEdges {0}` is empty and every polynomial
section on it is constant on `CoverConfig G`. -/
theorem section_singleton_stencil_const {G : YM.Gauge} {d : ℕ} {F : YM.Labels.Frame G d}
    (D : YM.Source.SectionData F) (h0 : D.stencil = {0}) (c : F.Coeff)
    (U V : YM.Wilson.CoverConfig G) :
    D.evaluate c U = D.evaluate c V := by
  apply D.cylinder_local c
  intro e he1 he2
  rw [h0, Finset.coe_singleton, Set.mem_singleton_iff] at he1 he2
  rw [he1, zero_add] at he2
  have h1 : (YM.Lattice.step e.2 : YM.Lattice.Cover) e.2 = 1 := by simp [YM.Lattice.step_apply]
  have h0' : (YM.Lattice.step e.2 : YM.Lattice.Cover) e.2 = 0 := congrFun he2 e.2
  omega

/-- Every `Family.O N p v o` is supported inside the symmetric closed time slab
`timeSlab o (stencilRadius (C.localSection d).stencil)` (with strictly nonwrapping half-width
`20 * (R_d + 1) ≤ (C.side N p).val` whenever `C.ref d ≤ N`), making it a bounded,
gauge-invariant, symmetric thick-slab observable. -/
theorem footprint_subset_timeSlab {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d : ℕ} (hfit : C.ref d ≤ N) (o : YM.Lattice.Site (C.side N p)) :
    ((C.localSection d).footprint o : Set (YM.Lattice.Site (C.side N p))) ⊆
      timeSlab o (stencilRadius (C.localSection d).stencil) := by
  intro z hz
  rw [Finset.mem_coe, YM.Source.SectionData.footprint, Finset.mem_image] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  change (YM.Lattice.lift (YM.Lattice.wrap (C.side N p) x + o - o) YM.timeAxis).natAbs ≤
    stencilRadius (C.localSection d).stencil
  have hbound : ∀ i : YM.Axis,
      -(C.side N p).val < 2 * (x i : ℤ) ∧ 2 * (x i : ℤ) ≤ (C.side N p).val := by
    intro i
    have hp := hC.places d N p hfit x hx i
    omega
  have hlift : YM.Lattice.lift (YM.Lattice.wrap (C.side N p) x + o - o) = x := by
    rw [add_sub_cancel_right]
    exact YM.Lattice.lift_eq_iff.mpr ⟨rfl, hbound⟩
  rw [hlift]
  have h1 : (x YM.timeAxis).natAbs ≤ Finset.univ.sup fun i : YM.Axis => (x i).natAbs :=
    Finset.le_sup (f := fun i : YM.Axis => (x i).natAbs) (Finset.mem_univ YM.timeAxis)
  exact h1.trans (Finset.le_sup (f := fun y : YM.Lattice.Cover =>
    Finset.univ.sup fun i : YM.Axis => (y i).natAbs) hx)

/-- Locality of `Family.O N p v o` on the symmetric time slab `timeSlab o R_d`. -/
theorem familyO_localOn_timeSlab {G : YM.Gauge} (C : YM.Family G) (hC : C.Makes)
    {N p d : ℕ} (hfit : C.ref d ≤ N) (v : C.label d) (o : YM.Lattice.Site (C.side N p)) :
    YM.Lattice.LocalOn (timeSlab o (stencilRadius (C.localSection d).stencil)) (C.O N p v o) := by
  intro U V hagree
  exact C.localO N p d v o U V
    (YM.Lattice.agrees_mono hagree (footprint_subset_timeSlab C hC hfit o))

/-- **Exact Hyperoctahedral Time-Extent Lemma:** For any `Makes` family, if `C.O N p v o` is
non-constant on the finite Wilson space, then `R_d = stencilRadius (C.localSection d).stencil ≥ 1`
and `(C.localSection d).stencil` contains symmetric witnesses `y⁺, y⁻` at both `+R_d` and `-R_d`
along `YM.timeAxis` (with `20 * (R_d + 1) ≤ (C.side N p).val`). -/
theorem sound_nonconstant_implies_positive_time_radius {G : YM.Gauge} (C : YM.Family G)
    (hC : C.Makes) {N p d : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hnc : ∃ U V : YM.Wilson.Config G (C.side N p), C.O N p v o U ≠ C.O N p v o V) :
    let R := stencilRadius (C.localSection d).stencil
    1 ≤ R ∧
      20 * (R + 1) ≤ (C.side N p).val ∧
      ∃ yPos yNeg : YM.Lattice.Cover,
        yPos ∈ (C.localSection d).stencil ∧
        yNeg ∈ (C.localSection d).stencil ∧
        yPos YM.timeAxis = (R : ℤ) ∧
        yNeg YM.timeAxis = -(R : ℤ) := by
  intro R
  have hsound := hC.sections d
  have hne_single : (C.localSection d).stencil ≠ {0} := by
    intro h0
    obtain ⟨U, V, hUV⟩ := hnc
    apply hUV
    simp only [familyO_unfold, YM.Source.SectionData.places]
    congr 1
    exact section_singleton_stencil_const (C.localSection d) h0 _ _ _
  have hne_empty : (C.localSection d).stencil.Nonempty := ⟨0, hsound.anchored⟩
  -- Pick a site achieving the supremum `R`
  obtain ⟨x, hx, hRx⟩ := Finset.exists_mem_eq_sup (C.localSection d).stencil hne_empty
    (fun y => Finset.univ.sup fun i : YM.Axis => (y i).natAbs)
  obtain ⟨i, _, hRi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset YM.Axis)
    Finset.univ_nonempty (fun j : YM.Axis => (x j).natAbs)
  have hR_eq : R = (x i).natAbs := hRx.trans hRi
  have hR_pos : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    apply hne_single
    apply Finset.Subset.antisymm
    · intro y hy
      rw [Finset.mem_singleton]
      funext j
      have hj : (y j).natAbs ≤ R :=
        (Finset.le_sup (f := fun k : YM.Axis => (y k).natAbs) (Finset.mem_univ j)).trans
          (Finset.le_sup (f := fun z : YM.Lattice.Cover =>
            Finset.univ.sup fun k : YM.Axis => (z k).natAbs) hy)
      have hj0 : (y j).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp hj0
    · intro y hy
      rw [Finset.mem_singleton.mp hy]
      exact hsound.anchored
  have h20 : 20 * (R + 1) ≤ (C.side N p).val := by
    rw [hR_eq]
    exact hC.places d N p hfit x hx i
  -- Rotate axis `i` onto `YM.timeAxis`, then choose the sign flip so `yPos timeAxis = +R`
  let sSwap : YM.Signed := ⟨Equiv.swap i YM.timeAxis, fun _ => false⟩
  let z0 : YM.Lattice.Cover := sSwap.act x
  have hz0_mem : z0 ∈ (C.localSection d).stencil := by
    rw [← hsound.stable sSwap]
    exact Finset.mem_image_of_mem _ hx
  have hz0_time : z0 YM.timeAxis = x i := by
    have h := YM.Signed.act_at sSwap x i
    simpa [z0, sSwap] using h
  let sFlip : YM.Signed := YM.Signed.mirror YM.timeAxis
  let z1 : YM.Lattice.Cover := sFlip.act z0
  have hz1_mem : z1 ∈ (C.localSection d).stencil := by
    rw [← hsound.stable sFlip]
    exact Finset.mem_image_of_mem _ hz0_mem
  have hz1_time : z1 YM.timeAxis = -z0 YM.timeAxis := by
    have h := YM.Signed.act_at sFlip z0 YM.timeAxis
    simpa [z1, sFlip, YM.Signed.mirror] using h
  refine ⟨hR_pos, h20, ?_⟩
  rcases le_or_gt 0 (x i) with hxi | hxi
  · refine ⟨z0, z1, hz0_mem, hz1_mem, ?_, ?_⟩
    · rw [hz0_time, hR_eq, Int.natAbs_of_nonneg hxi]
    · rw [hz1_time, hz0_time, hR_eq, Int.natAbs_of_nonneg hxi]
  · refine ⟨z1, z0, hz1_mem, hz0_mem, ?_, ?_⟩
    · rw [hz1_time, hz0_time, hR_eq, Int.ofNat_natAbs_of_nonpos hxi.le]
    · rw [hz0_time, hR_eq, Int.ofNat_natAbs_of_nonpos hxi.le, neg_neg]

/-- **Exact Spatial-Slice Obstruction:** For any `Makes` family with `C.ref d ≤ N`, if
`C.O N p v o` is non-constant, its microscopic footprint `(C.localSection d).footprint o` is
**never** contained in the single spatial slice `spatialSlice o` (in fact it contains points
strictly in the future slice `o_3 + R_d` and strictly in the past slice `o_3 - R_d`). -/
theorem not_footprint_subset_spatialSlice_of_nonconstant {G : YM.Gauge} (C : YM.Family G)
    (hC : C.Makes) {N p d : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p))
    (hnc : ∃ U V : YM.Wilson.Config G (C.side N p), C.O N p v o U ≠ C.O N p v o V) :
    ¬ (((C.localSection d).footprint o : Set (YM.Lattice.Site (C.side N p))) ⊆ spatialSlice o) := by
  obtain ⟨hR_pos, h20, yPos, _, hyPos, _, hyPos_t, _⟩ :=
    sound_nonconstant_implies_positive_time_radius C hC hfit v o hnc
  intro hsub
  have hmem : YM.Lattice.wrap (C.side N p) yPos + o ∈ spatialSlice o :=
    hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyPos))
  change (YM.Lattice.wrap (C.side N p) yPos + o) YM.timeAxis = o YM.timeAxis at hmem
  have hzero : (YM.Lattice.wrap (C.side N p) yPos) YM.timeAxis = 0 := by
    have := congrArg (· - o YM.timeAxis) hmem
    simpa [Pi.add_apply] using this
  change ((yPos YM.timeAxis : ℤ) : ZMod (C.side N p).val) = 0 at hzero
  rw [hyPos_t] at hzero
  have hnat : ((stencilRadius (C.localSection d).stencil : ℕ) : ZMod (C.side N p).val) = 0 := by
    simpa using hzero
  have hdvd : (C.side N p).val ∣ stencilRadius (C.localSection d).stencil :=
    (ZMod.natCast_eq_zero_iff _ _).mp hnat
  have hle : (C.side N p).val ≤ stencilRadius (C.localSection d).stencil :=
    Nat.le_of_dvd hR_pos hdvd
  omega

/-- **Spatial-Slice Obstruction for Concrete `d = 4` Magnetic Curvature-Squared** (no spectral or
phase hypotheses; finite-volume, under the hypotheses listed below):
Even though `magCurvSqLabel G = F_{01}^2` is purely spatial at the continuum jet level, its
native `Family.O` footprint `(C.localSection 4).footprint o` is NEVER contained in a single
spatial slice `spatialSlice o` whenever `Nontrivial G.Color`, `C.Makes`, and `C.ref 4 ≤ N`. -/
theorem magCurvSq_not_spatialSlice {G : YM.Gauge} [Nontrivial G.Color] (C : YM.Family G)
    (hC : C.Makes) {N p : ℕ} (hfit : C.ref 4 ≤ N) (o : YM.Lattice.Site (C.side N p)) :
    ¬ (((C.localSection 4).footprint o : Set (YM.Lattice.Site (C.side N p))) ⊆ spatialSlice o) :=
  not_footprint_subset_spatialSlice_of_nonconstant C hC hfit (bareMagCurvSqCoeff C N p) o
    (familyO_magCurvSq_nonconstant C hC hfit o)

end SupportClassification

-- ============================================================================
-- Section 5: Literal Finite-Wilson Identity on MLX2's `CanonicalSU2Wilson`
-- ============================================================================

section CanonicalSU2Dictionary

/-- Pullback of November's `Family.O N p v o` onto MLX2's canonical 4D periodic `SU(2)`
configuration space `GaugeConfig (C.side N p).val` along `cfgEquiv (C.side N p)`. -/
def familyOOnCanonical (C : YM.Family NovSUtwo) (N p d : ℕ) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p)) :
    MathIR.YM.CanonicalSU2Wilson.GaugeConfig (C.side N p).val → ℂ :=
  fun U => C.O N p v o ((cfgEquiv (C.side N p)).symm U)

/-- Literal one-point finite-Wilson expectation identity identifying November's
`C.omega N p (C.O N p v o)` with the Bochner integral of `familyOOnCanonical C N p v o`
under MLX2's `canonicalWilsonMeasure`. -/
theorem familyO_canonical_moment_eq (C : YM.Family NovSUtwo) (N p d : ℕ)
    (hl : 3 ≤ (C.side N p).val) (v : C.label d) (o : YM.Lattice.Site (C.side N p)) :
    C.omega N p (C.O N p v o) =
      ∫ U, familyOOnCanonical C N p d v o U ∂
        canonicalWilsonMeasure (C.side N p).val hl (C.beta N p) := by
  unfold YM.Family.omega
  have hcomp : C.O N p v o = familyOOnCanonical C N p d v o ∘ cfgEquiv (C.side N p) := by
    funext U
    simp [familyOOnCanonical]
  rw [hcomp]
  exact (wilson_moment_eq (C.side N p) hl (C.beta N p) (familyOOnCanonical C N p d v o)).symm

/-- Literal `n`-point finite-Wilson expectation identity identifying November's
`C.numeric N p w x` (and `(YangMills.wilsonFamily C).finiteMoment N p w x`) with the Bochner
integral of the product of `familyOOnCanonical` observables under MLX2's
`canonicalWilsonMeasure`. -/
theorem familyO_canonical_finiteProduct_moment_eq (C : YM.Family NovSUtwo) (N p n : ℕ)
    (hl : 3 ≤ (C.side N p).val)
    (w : Fin n → C.book.Token) (x : Fin n → YM.Lattice.Site (C.side N p)) :
    C.numeric N p w x =
      ∫ U, (∏ i : Fin n, familyOOnCanonical C N p (w i).1 (w i).2 (x i) U) ∂
        canonicalWilsonMeasure (C.side N p).val hl (C.beta N p) := by
  rw [C.num]
  change YM.Wilson.moment (C.beta N p) (fun U => ∏ i : Fin n, C.O N p (w i).2 (x i) U) = _
  have hcomp : (fun U => ∏ i : Fin n, C.O N p (w i).2 (x i) U) =
      (fun U => ∏ i : Fin n, familyOOnCanonical C N p (w i).1 (w i).2 (x i) U) ∘
        cfgEquiv (C.side N p) := by
    funext U
    simp [familyOOnCanonical]
  rw [hcomp]
  exact (wilson_moment_eq (C.side N p) hl (C.beta N p)
    (fun U => ∏ i : Fin n, familyOOnCanonical C N p (w i).1 (w i).2 (x i) U)).symm

end CanonicalSU2Dictionary

-- ============================================================================
-- Section 6: Explicit Axiom Audit
-- ============================================================================

#print axioms familyO_unfold
#print axioms familyO_mesh_factor_eq
#print axioms wilsonFamily_insertion_eq_familyO
#print axioms familyO_bare_stencil_recovery
#print axioms familyO_bounded_continuous_gaugeInvariant
#print axioms affine_mirror_timeAxis_eq_timeMirror
#print axioms pull_mirror_timeAxis_eq_timeMirrorLinks
#print axioms familyO_translation
#print axioms familyO_os_adjoint_reflection
#print axioms familyO_refUnit_eq_one
#print axioms gradeZero_every_token_constant
#print axioms magCurvSqLabel_real
#print axioms read_scaleJet_magCurvSq
#print axioms magCurvSqLabel_nontrivial_eval
#print axioms familyO_magCurvSq_nonconstant
#print axioms footprint_subset_timeSlab
#print axioms familyO_localOn_timeSlab
#print axioms sound_nonconstant_implies_positive_time_radius
#print axioms not_footprint_subset_spatialSlice_of_nonconstant
#print axioms magCurvSq_not_spatialSlice
#print axioms familyO_canonical_moment_eq
#print axioms familyO_canonical_finiteProduct_moment_eq

end NovemberBridge

#print axioms NovemberBridge.wilsonFamily_reflected_word_moment_eq
