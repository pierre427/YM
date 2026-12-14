import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import NovemberBridge.WilsonMarkedTransfer
import NovemberBridge.FamilyOFieldDictionary

/-!
# Exact Time-Axis Reconciliation (`YM.timeAxis = 3` ↔ Canonical Axis `0`) for November's 4D `SU(2)` Wilson Law

This module reconciles the Euclidean time-axis convention of the pinned November submission
(`YM.timeAxis = Fin.last 3 = 3`, used in `NovemberBridge.FamilyOFieldDictionary` and
`YangMills.Wilson.timeMirror` / `timeMirrorLinks`) with the canonical temporal-axis convention
(`timeAxis = 0`, spatial axes `1, 2, 3`) used in `NovemberBridge.WilsonMarkedTransfer` and
MLX2's `MathIR.YM` transfer-operator / integrated-Polyakov-seam trace theorems.

Because the 4D periodic Wilson measure on `(ZMod l)^4` is exactly isotropic under all
coordinate permutations `σ : Equiv.Perm (Fin 4)`, the reconciliation is an **exact,
measure-preserving, gauge-equivariant, reflection-conjugating isomorphism** of the finite-volume
lattice theory — requiring zero phase, spectral-gap, simplicity, multi-point, or continuum-limit
assumptions:

1. **Section 1 — General Coordinate Permutation Transport on the Actual Finite Wilson Law:**
   - For any `σ : Equiv.Perm (Fin 4)`, defines `permSite σ`, `permSiteEquiv σ l`, `permLink σ l`,
     `permFace σ l`, and the measurable configuration equivalence
     `permCfgEquivG σ l : YM.Wilson.Config G l ≃ᵐ YM.Wilson.Config G l` (specialized to
     `permCfgEquiv σ l` on `NovSUtwo`).
   - Proves exact positive-step transport (`permSite_add_step`), gauge equivariance
     (`permCfgEquivG_gauge`, `gaugeInvariant_comp_permCfgEquivG`), product-Haar preservation
     (`measurePreserving_permCfgEquivG_prior`), plaquette-action invariance
     (`wilsonEnergy_permCfgEquivG`, using `G.price_inv` whenever `σ` reverses an ordered axis pair
     `μ < ν`), partition invariance, and exact Wilson-law preservation
     (`measurePreserving_permCfgEquiv_wilsonLaw`, `yangMills_wilsonLaw_map_permCfgEquiv`,
     `wilsonLaw_integral_permCfgEquiv`).
   - Fixes the canonical cyclic reconciliation permutation `timeAxisPerm : Equiv.Perm (Fin 4)`
     sending `YM.timeAxis = 3 ↦ 0` and `(0, 1, 2) ↦ (1, 2, 3)` (preserving the exact spatial
     `(x, y, z)` coordinate order without swapping spatial axes), and records its parity
     `Equiv.Perm.sign timeAxisPerm = -1`.

2. **Section 2 — Reconciled Axis-`3` Slice/Mark Pullback & Integrated Polyakov-Seam Trace Theorems:**
   - Defines native `YM.timeAxis = 3` spatial-slice and temporal-link extractors
     (`novTime3SliceCfg`, `novTime3TemporalSliceCfg`) directly via `permCfgEquiv timeAxisPerm l`,
     and proves explicit coordinate formulas showing `novTime3SliceCfg l t U` literally reads the
     spatial links `μ ∈ {0, 1, 2}` on the hyperplane `x 3 = t` and `novTime3TemporalSliceCfg l t U`
     literally reads the positive `μ = 3` links from `x 3 = t` to `x 3 = t + 1`.
   - Defines `novTime3SliceMark` (`d_slab = 0`) and `novTime3TwoSliceMark` (`d_slab = 1`), proves
     4D gauge invariance (`YM.Lattice.GaugeInvariant`) for both, and transports all integrated
     Polyakov-seam marked-transfer trace theorems from `WilsonMarkedTransfer.lean` literally onto
     `YM.timeAxis = 3` (for both `YM.Wilson.law NovSUtwo l β` and `YangMills.wilsonLaw`, including
     the `t₁ = t₂` and `t = 0` zero-separation endpoints).

3. **Section 3 — Exact Reflection Conjugation & Concrete Reflected Insertion Identity:**
   - Defines axis-`0` link reflection `time0Mirror` / `time0MirrorLinks` (exact analogue of
     `YangMills.Wilson.timeMirror` / `timeMirrorLinks` on axis `0`) and proves exact conjugation
     under `timeAxisPerm`:
     `permCfgEquivG timeAxisPerm l (novTime3MirrorLinks U) = time0MirrorLinks (permCfgEquivG timeAxisPerm l U)`.
   - Proves exact pullback identities under `novTime3MirrorLinks` for arbitrary single-slice
     (`d_slab = 0`) and two-slice (`d_slab = 1`) marks, showing that `novTime3TwoSliceMark l t F`
     pulled back by `novTime3MirrorLinks` is literally
     `novTime3TwoSliceMark l (-(t + 1)) (reflectTwoSliceMark (NovSpatialTorus l) F)`.
   - Instantiates both concrete gauge-invariant marks on `YM.timeAxis = 3`:
     - `spatialPlaqMark` (`d_slab = 0`, `xy`-plaquette in axes `(0, 1)` on hyperplane `x 3 = t`),
     - `bareTemporalPlaquetteMark` (`d_slab = 1`, temporal plaquette in axes `(0, 3)` on step `t → t + 1`),
     proving their literal `1 - NovSUtwo.price (YM.Lattice.faceValue ...)` formulas and exact
     reflection identities.
   - Connects directly to `FamilyOFieldDictionary.familyO_os_adjoint_reflection` for arbitrary
     `Family.O` insertions `C.O N p v o` (explicitly keeping engineering field grade `d` separate
     from temporal slab width `d_slab`).

4. **Section 4 — Explicit Scope & Orientation Contract:**
   - Summarizes the shared orientation contract between `YM.timeAxis = 3` and canonical axis `0`.

`what_it_does_not_establish`:
  - **Covered:** exact finite-volume coordinate-permutation transport (`L ≥ 3`, `L ≥ 4` for
    two-slice marks), native `YM.timeAxis = 3` single-slice (`d_slab = 0`) and two-slice
    (`d_slab = 1`) integrated-Polyakov-seam trace identities, exact axis-`3` ↔ axis-`0`
    reflection conjugation, concrete spatial/temporal plaquette reflected-insertion identities,
    and exact axis-`0` reflection transport of `Family.O` insertions.
  - **Not covered:** multi-slice (`d_slab ≥ 2`) slab transfer operators for thick `Family.O`
    stencils, multi-point (`k ≥ 3`) marked-transfer trace ratios, cutoff-uniform (`a → 0`)
    mark-norm bounds, volume-uniform spectral gap, or continuum decay
    (`scope: "exploratory_research"`).
  - Strictly separates engineering field grade `d` (in `C.label d`) from temporal slab width
    `d_slab`.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set
open scoped BigOperators ENNReal Topology RealInnerProductSpace
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalSU2Wilson
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.PhysicalWilsonTransferOperator
open MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap
open MathIR.YM.SU2PeriodicTemporalGaugeHaarPushforward
open MathIR.YM.SU2PhysicalTransferEigenbasis
open MathIR.YM.SU2MarkedSliceMulPeriodicTrace
open MathIR.YM.SU2TwoSliceMarkedPeriodicTrace
open MathIR.YM.SU2TwoSliceMarkedZeroSepEndpoint
open MathIR.YM

-- ============================================================================
-- Section 1: General Coordinate Permutation Transport on the Finite Wilson Law
-- ============================================================================

/-- Permute the 4 coordinates of a November torus site `x : YM.Lattice.Site l` along
`σ : Equiv.Perm (Fin 4)` so that axis `μ` is sent to axis `σ μ`:
`(permSite σ x) (σ μ) = x μ`. -/
def permSite (σ : Equiv.Perm (Fin 4)) {l : ℕ+} (x : YM.Lattice.Site l) : YM.Lattice.Site l :=
  fun μ => x (σ.symm μ)

/-- Equivalence on torus sites induced by a coordinate permutation `σ : Equiv.Perm (Fin 4)`. -/
def permSiteEquiv (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    YM.Lattice.Site l ≃ YM.Lattice.Site l where
  toFun := permSite σ
  invFun := permSite σ.symm
  left_inv x := by
    funext μ
    simp [permSite]
  right_inv x := by
    funext μ
    simp [permSite]

@[simp] theorem permSiteEquiv_apply (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (x : YM.Lattice.Site l) :
    permSiteEquiv σ l x = permSite σ x := rfl

@[simp] theorem permSiteEquiv_symm_apply (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (x : YM.Lattice.Site l) :
    (permSiteEquiv σ l).symm x = permSite σ.symm x := rfl

@[simp] theorem permSite_apply_perm (σ : Equiv.Perm (Fin 4)) {l : ℕ+}
    (x : YM.Lattice.Site l) (μ : Fin 4) :
    permSite σ x (σ μ) = x μ := by
  simp [permSite]

theorem permSite_add (σ : Equiv.Perm (Fin 4)) {l : ℕ+} (x y : YM.Lattice.Site l) :
    permSite σ (x + y) = permSite σ x + permSite σ y := by
  funext μ
  rfl

theorem permSite_sub (σ : Equiv.Perm (Fin 4)) {l : ℕ+} (x y : YM.Lattice.Site l) :
    permSite σ (x - y) = permSite σ x - permSite σ y := by
  funext μ
  rfl

/-- Positive lattice steps map to positive lattice steps:
`permSite σ (x + step μ) = permSite σ x + step (σ μ)`. -/
theorem permSite_add_step (σ : Equiv.Perm (Fin 4)) {l : ℕ+} (x : YM.Lattice.Site l) (μ : Fin 4) :
    permSite σ (x + YM.Lattice.step μ) = permSite σ x + YM.Lattice.step (σ μ) := by
  funext ν
  simp only [permSite, Pi.add_apply, YM.Lattice.step_apply]
  by_cases h : ν = σ μ
  · subst h
    simp
  · have h' : σ.symm ν ≠ μ := by
      intro heq
      exact h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

/-- Negative lattice steps map to negative lattice steps:
`permSite σ (x - step μ) = permSite σ x - step (σ μ)`. -/
theorem permSite_sub_step (σ : Equiv.Perm (Fin 4)) {l : ℕ+} (x : YM.Lattice.Site l) (μ : Fin 4) :
    permSite σ (x - YM.Lattice.step μ) = permSite σ x - YM.Lattice.step (σ μ) := by
  funext ν
  simp only [permSite, Pi.sub_apply, YM.Lattice.step_apply]
  by_cases h : ν = σ μ
  · subst h
    simp
  · have h' : σ.symm ν ≠ μ := by
      intro heq
      exact h (by rw [← heq, Equiv.apply_symm_apply])
    simp [h, h']

/-- Bijection on oriented torus links induced by `σ : Equiv.Perm (Fin 4)`:
maps `(x, μ)` to `(permSite σ x, σ μ)`. -/
def permLink (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    YM.Lattice.Edge (YM.Lattice.Site l) ≃ YM.Lattice.Edge (YM.Lattice.Site l) :=
  Equiv.prodCongr (permSiteEquiv σ l) σ

@[simp] theorem permLink_apply (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (x : YM.Lattice.Site l) (μ : Fin 4) :
    permLink σ l (x, μ) = (permSite σ x, σ μ) := rfl

@[simp] theorem permLink_symm_apply (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (x : YM.Lattice.Site l) (μ : Fin 4) :
    (permLink σ l).symm (x, μ) = (permSite σ.symm x, σ.symm μ) := rfl

/-- Bijection on ordered plaquette planes `{ (i, j) : Fin 4 × Fin 4 // i < j }` induced by
`σ : Equiv.Perm (Fin 4)` (reordering `(σ i, σ j)` to `(σ j, σ i)` whenever `σ j < σ i`). -/
def permDir (σ : Equiv.Perm (Fin 4)) :
    { p : Fin 4 × Fin 4 // p.1 < p.2 } ≃ { p : Fin 4 × Fin 4 // p.1 < p.2 } where
  toFun p :=
    if h : σ p.1.1 < σ p.1.2 then
      ⟨(σ p.1.1, σ p.1.2), h⟩
    else
      ⟨(σ p.1.2, σ p.1.1), lt_of_le_of_ne (le_of_not_gt h) (fun heq =>
        (ne_of_lt p.2) (σ.injective heq.symm))⟩
  invFun p :=
    if h : σ.symm p.1.1 < σ.symm p.1.2 then
      ⟨(σ.symm p.1.1, σ.symm p.1.2), h⟩
    else
      ⟨(σ.symm p.1.2, σ.symm p.1.1), lt_of_le_of_ne (le_of_not_gt h) (fun heq =>
        (ne_of_lt p.2) (σ.symm.injective heq.symm))⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    dsimp only
    by_cases h : σ i < σ j
    · simp [h, hij]
    · have hnot : ¬ (j < i) := not_lt_of_gt hij
      simp [h, hnot]
  right_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    dsimp only
    by_cases h : σ.symm i < σ.symm j
    · simp [h, hij]
    · have hnot : ¬ (j < i) := not_lt_of_gt hij
      simp [h, hnot]

/-- Bijection on oriented 4D torus faces induced by `σ : Equiv.Perm (Fin 4)`. -/
def permFace (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    YM.Lattice.Face (YM.Lattice.Per l) ≃ YM.Lattice.Face (YM.Lattice.Per l) :=
  Equiv.prodCongr (permSiteEquiv σ l) (permDir σ)

/-- Measurable configuration equivalence on `YM.Wilson.Config G l` induced by a coordinate
permutation `σ : Equiv.Perm (Fin 4)`, defined so that
`permCfgEquivG σ l U (permSite σ x, σ μ) = U (x, μ)`. -/
def permCfgEquivG {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    YM.Wilson.Config G l ≃ᵐ YM.Wilson.Config G l :=
  MeasurableEquiv.piCongrLeft (fun _ => G.El) (permLink σ l)

/-- Specialization of `permCfgEquivG` to November's `SU(2)` gauge group `NovSUtwo`. -/
abbrev permCfgEquiv (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    YM.Wilson.Config NovSUtwo l ≃ᵐ YM.Wilson.Config NovSUtwo l :=
  permCfgEquivG (G := NovSUtwo) σ l

theorem permCfgEquivG_apply {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config G l) (e : YM.Lattice.Edge (YM.Lattice.Site l)) :
    permCfgEquivG σ l U e = U ((permLink σ l).symm e) := by
  simp only [permCfgEquivG, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
    cast_eq]

theorem permCfgEquivG_symm_apply {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config G l) (e : YM.Lattice.Edge (YM.Lattice.Site l)) :
    (permCfgEquivG σ l).symm U e = U (permLink σ l e) := by
  change (Equiv.piCongrLeft (fun _ => G.El) (permLink σ l)).symm U e = _
  rw [Equiv.piCongrLeft_symm_apply]

theorem permCfgEquivG_apply_link {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config G l) (x : YM.Lattice.Site l) (μ : Fin 4) :
    permCfgEquivG σ l U (permSite σ x, σ μ) = U (x, μ) := by
  rw [permCfgEquivG_apply]
  change U ((permLink σ l).symm (permLink σ l (x, μ))) = U (x, μ)
  rw [Equiv.symm_apply_apply]

/-- Transport of a 4D lattice gauge transformation along `σ`. -/
def permGauge {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) {l : ℕ+}
    (g : YM.Lattice.Site l → G.El) : YM.Lattice.Site l → G.El :=
  fun y => g (permSite σ.symm y)

/-- `permCfgEquivG σ l` is strictly gauge-equivariant under November's 4D `YM.Lattice.gauge`. -/
theorem permCfgEquivG_gauge {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (g : YM.Lattice.Site l → G.El) (U : YM.Wilson.Config G l) :
    permCfgEquivG σ l (YM.Lattice.gauge g U) =
      YM.Lattice.gauge (permGauge σ g) (permCfgEquivG σ l U) := by
  funext ⟨y, ν⟩
  rw [permCfgEquivG_apply]
  unfold YM.Lattice.gauge permGauge
  simp only [permLink_symm_apply]
  rw [permCfgEquivG_apply, permLink_symm_apply, permSite_add_step σ.symm y ν]

/-- Precomposing any gauge-invariant observable with `permCfgEquivG σ l` preserves
`YM.Lattice.GaugeInvariant`. -/
theorem gaugeInvariant_comp_permCfgEquivG {G : YM.Gauge} {α : Type*}
    (σ : Equiv.Perm (Fin 4)) (l : ℕ+) {F : YM.Wilson.Config G l → α}
    (hF : YM.Lattice.GaugeInvariant F) :
    YM.Lattice.GaugeInvariant (fun U => F (permCfgEquivG σ l U)) := by
  intro g U
  dsimp only
  rw [permCfgEquivG_gauge σ l g U]
  exact hF (permGauge σ g) (permCfgEquivG σ l U)

/-- Exact product-Haar preservation for any coordinate permutation `σ : Equiv.Perm (Fin 4)`
and any gauge group `G : YM.Gauge`. -/
theorem measurePreserving_permCfgEquivG_prior {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    MeasurePreserving (permCfgEquivG (G := G) σ l)
      (YM.Wilson.prior G l) (YM.Wilson.prior G l) := by
  unfold YM.Wilson.prior permCfgEquivG
  exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => G.probHaar) (permLink σ l)

/-- Exact product-Haar preservation on `NovSUtwo`. -/
theorem measurePreserving_permCfgEquiv_prior (σ : Equiv.Perm (Fin 4)) (l : ℕ+) :
    MeasurePreserving (permCfgEquiv σ l)
      (YM.Wilson.prior NovSUtwo l) (YM.Wilson.prior NovSUtwo l) :=
  measurePreserving_permCfgEquivG_prior σ l

private lemma faceValue_expand {G : YM.Gauge} {l : ℕ+}
    (U : YM.Wilson.Config G l) (x : YM.Lattice.Site l) (i j : Fin 4) (hij : i < j) :
    YM.Lattice.faceValue U (x, ⟨(i, j), hij⟩) =
      U (x, i) * (U (x + YM.Lattice.step i, j) *
        ((U (x + YM.Lattice.step j, i))⁻¹ * (U (x, j))⁻¹)) := by
  simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
    YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
    YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
  congr 4 <;> abel_nf

/-- When `σ i < σ j`, `faceValue` is preserved directly under `permCfgEquivG σ l`. -/
theorem faceValue_permCfgEquivG_lt {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config G l) (x : YM.Lattice.Site l) {i j : Fin 4}
    (hij : i < j) (hσ : σ i < σ j) :
    YM.Lattice.faceValue (permCfgEquivG σ l U) (permFace σ l (x, ⟨(i, j), hij⟩)) =
      YM.Lattice.faceValue U (x, ⟨(i, j), hij⟩) := by
  have hface : permFace σ l (x, ⟨(i, j), hij⟩) = (permSite σ x, ⟨(σ i, σ j), hσ⟩) := by
    simp [permFace, permDir, hσ]
  rw [hface, faceValue_expand, faceValue_expand]
  rw [permCfgEquivG_apply_link σ l U x i,
    ← permSite_add_step σ x i, permCfgEquivG_apply_link σ l U (x + YM.Lattice.step i) j,
    ← permSite_add_step σ x j, permCfgEquivG_apply_link σ l U (x + YM.Lattice.step j) i,
    permCfgEquivG_apply_link σ l U x j]

/-- When `σ j < σ i`, `faceValue` is inverted under `permCfgEquivG σ l`. -/
theorem faceValue_permCfgEquivG_gt {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config G l) (x : YM.Lattice.Site l) {i j : Fin 4}
    (hij : i < j) (hσ : ¬ (σ i < σ j)) :
    YM.Lattice.faceValue (permCfgEquivG σ l U) (permFace σ l (x, ⟨(i, j), hij⟩)) =
      (YM.Lattice.faceValue U (x, ⟨(i, j), hij⟩))⁻¹ := by
  have hlt : σ j < σ i :=
    lt_of_le_of_ne (le_of_not_gt hσ) (fun heq => (ne_of_lt hij) (σ.injective heq.symm))
  have hface : permFace σ l (x, ⟨(i, j), hij⟩) = (permSite σ x, ⟨(σ j, σ i), hlt⟩) := by
    simp [permFace, permDir, hσ]
  rw [hface, faceValue_expand, faceValue_expand]
  rw [permCfgEquivG_apply_link σ l U x j,
    ← permSite_add_step σ x j, permCfgEquivG_apply_link σ l U (x + YM.Lattice.step j) i,
    ← permSite_add_step σ x i, permCfgEquivG_apply_link σ l U (x + YM.Lattice.step i) j,
    permCfgEquivG_apply_link σ l U x i]
  simp [mul_inv_rev, mul_assoc]

/-- Exact plaquette-action invariance under any coordinate permutation `σ : Equiv.Perm (Fin 4)`:
`YM.Wilson.energy (permCfgEquivG σ l U) = YM.Wilson.energy U`. -/
theorem wilsonEnergy_permCfgEquivG {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config G l) :
    YM.Wilson.energy (permCfgEquivG σ l U) = YM.Wilson.energy U := by
  unfold YM.Wilson.energy
  rw [← Equiv.sum_comp (permFace σ l) (fun p => G.price (YM.Lattice.faceValue (permCfgEquivG σ l U) p))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  by_cases hσ : σ i < σ j
  · rw [faceValue_permCfgEquivG_lt σ l U x hij hσ]
  · rw [faceValue_permCfgEquivG_gt σ l U x hij hσ, G.price_inv]

/-- Plaquette-action invariance on `NovSUtwo`. -/
theorem wilsonEnergy_permCfgEquiv (σ : Equiv.Perm (Fin 4)) (l : ℕ+)
    (U : YM.Wilson.Config NovSUtwo l) :
    YM.Wilson.energy (permCfgEquiv σ l U) = YM.Wilson.energy U :=
  wilsonEnergy_permCfgEquivG σ l U

/-- Exact Boltzmann bare-weight invariance under `permCfgEquivG σ l`. -/
theorem wilsonBare_permCfgEquivG {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ)
    (U : YM.Wilson.Config G l) :
    YM.Wilson.bare β (permCfgEquivG σ l U) = YM.Wilson.bare β U := by
  unfold YM.Wilson.bare
  rw [wilsonEnergy_permCfgEquivG σ l U]

/-- Exact partition-function invariance under `permCfgEquivG σ l`. -/
theorem wilsonPartition_permCfgEquivG {G : YM.Gauge} (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ) :
    ∫ U, YM.Wilson.bare β (permCfgEquivG (G := G) σ l U) ∂(YM.Wilson.prior G l) =
      YM.Wilson.partition G l β := by
  simp_rw [wilsonBare_permCfgEquivG σ l β]
  rfl

/-- Exact normalized finite Wilson-law preservation under any coordinate permutation
`σ : Equiv.Perm (Fin 4)` for any gauge group `G : YM.Gauge`. -/
theorem measurePreserving_permCfgEquivG_wilsonLaw {G : YM.Gauge}
    (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ) :
    MeasurePreserving (permCfgEquivG (G := G) σ l)
      (YM.Wilson.law G l β) (YM.Wilson.law G l β) :=
  YM.Wilson.law_preserved β (measurePreserving_permCfgEquivG_prior σ l)
    (wilsonEnergy_permCfgEquivG σ l)

/-- Exact finite Wilson-law preservation on `NovSUtwo`. -/
theorem measurePreserving_permCfgEquiv_wilsonLaw (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ) :
    MeasurePreserving (permCfgEquiv σ l)
      (YM.Wilson.law NovSUtwo l β) (YM.Wilson.law NovSUtwo l β) :=
  measurePreserving_permCfgEquivG_wilsonLaw σ l β

/-- Pushforward form of finite Wilson-law invariance on `NovSUtwo`. -/
theorem wilsonLaw_map_permCfgEquiv (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ) :
    Measure.map (permCfgEquiv σ l) (YM.Wilson.law NovSUtwo l β) =
      YM.Wilson.law NovSUtwo l β :=
  (measurePreserving_permCfgEquiv_wilsonLaw σ l β).map_eq

/-- Exact pushforward preservation for the public `YangMills.wilsonLaw` (via `YangMills.law_eq`). -/
theorem yangMills_wilsonLaw_map_permCfgEquiv (g : YangMills.GaugeGroup)
    (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ) :
    Measure.map (permCfgEquivG (G := g.core) σ l)
      (YangMills.wilsonLaw g l β g.core.probHaar) =
      YangMills.wilsonLaw g l β g.core.probHaar := by
  rw [YangMills.law_eq l β]
  exact (measurePreserving_permCfgEquivG_wilsonLaw σ l β).map_eq

/-- Exact Bochner-integral invariance under any coordinate permutation `σ : Equiv.Perm (Fin 4)`
for any observable `F` on `YM.Wilson.Config G l`. -/
theorem wilsonLaw_integral_permCfgEquivG {G : YM.Gauge} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ)
    (F : YM.Wilson.Config G l → E) :
    ∫ U, F (permCfgEquivG σ l U) ∂(YM.Wilson.law G l β) =
      ∫ U, F U ∂(YM.Wilson.law G l β) :=
  (measurePreserving_permCfgEquivG_wilsonLaw σ l β).integral_comp' F

/-- Exact Bochner-integral invariance on `NovSUtwo`. -/
theorem wilsonLaw_integral_permCfgEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ)
    (F : YM.Wilson.Config NovSUtwo l → E) :
    ∫ U, F (permCfgEquiv σ l U) ∂(YM.Wilson.law NovSUtwo l β) =
      ∫ U, F U ∂(YM.Wilson.law NovSUtwo l β) :=
  wilsonLaw_integral_permCfgEquivG σ l β F

/-- Exact Bochner-integral invariance on `YangMills.wilsonLaw`. -/
theorem yangMills_wilsonLaw_integral_permCfgEquiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : YangMills.GaugeGroup) (σ : Equiv.Perm (Fin 4)) (l : ℕ+) (β : ℝ)
    (F : YangMills.Configuration g l → E) :
    ∫ U, F (permCfgEquivG (G := g.core) σ l U) ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      ∫ U, F U ∂(YangMills.wilsonLaw g l β g.core.probHaar) := by
  rw [YangMills.law_eq l β]
  exact wilsonLaw_integral_permCfgEquivG (G := g.core) σ l β (fun U => F U)

/-- Canonical cyclic time-axis reconciliation permutation `timeAxisPerm : Equiv.Perm (Fin 4)`
sending November's `YM.timeAxis = 3` to canonical `timeAxis = 0` and preserving the spatial
`(x, y, z)` order `(0, 1, 2) ↦ (1, 2, 3)`. -/
def timeAxisPerm : Equiv.Perm (Fin 4) where
  toFun
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
    | ⟨2, _⟩ => ⟨3, by decide⟩
    | ⟨3, _⟩ => ⟨0, by decide⟩
  invFun
    | ⟨0, _⟩ => ⟨3, by decide⟩
    | ⟨1, _⟩ => ⟨0, by decide⟩
    | ⟨2, _⟩ => ⟨1, by decide⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩
  left_inv μ := by fin_cases μ <;> rfl
  right_inv μ := by fin_cases μ <;> rfl

@[simp] theorem timeAxisPerm_timeAxis : timeAxisPerm YM.timeAxis = timeAxis := rfl

@[simp] theorem timeAxisPerm_symm_timeAxis : timeAxisPerm.symm timeAxis = YM.timeAxis := rfl

@[simp] theorem timeAxisPerm_spatial (d : Fin 3) :
    timeAxisPerm d.castSucc = spatialAxis d := by
  fin_cases d <;> rfl

@[simp] theorem timeAxisPerm_symm_spatialAxis (d : Fin 3) :
    timeAxisPerm.symm (spatialAxis d) = d.castSucc := by
  fin_cases d <;> rfl

/-- Explicit parity of the cyclic 4-cycle `timeAxisPerm`: `Equiv.Perm.sign timeAxisPerm = -1`. -/
theorem sign_timeAxisPerm : Equiv.Perm.sign timeAxisPerm = -1 := by
  decide

-- ============================================================================
-- Section 2: Reconciled Axis-3 Slice/Mark Pullback & Polyakov-Seam Trace Theorems
-- ============================================================================

/-- Lift a `(time, space)` pair `(t, (x, y, z))` to November's native `YM.timeAxis = 3` 4D torus
site `fun | 0 => x | 1 => y | 2 => z | 3 => t`. -/
def novSiteOfTimeSpace3 (l : ℕ+) (t : Fin l.val) (s : (NovSpatialTorus l).Site) :
    YM.Lattice.Site l :=
  permSite timeAxisPerm.symm (novSiteOfTimeSpace l t s)

/-- Explicit coordinate formula for `novSiteOfTimeSpace3`: axis `3` is `t`, and axes `0, 1, 2`
are `s = (x, y, z)` in exact order. -/
theorem novSiteOfTimeSpace3_coords (l : ℕ+) (t : Fin l.val) (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSiteOfTimeSpace3 l t s YM.timeAxis = ZMod.finEquiv l.val t ∧
    novSiteOfTimeSpace3 l t s 0 = ZMod.finEquiv l.val s.1 ∧
    novSiteOfTimeSpace3 l t s 1 = ZMod.finEquiv l.val s.2.1 ∧
    novSiteOfTimeSpace3 l t s 2 = ZMod.finEquiv l.val s.2.2 := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  refine ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem permSite_timeAxisPerm_novSiteOfTimeSpace3 (l : ℕ+) (t : Fin l.val)
    (s : (NovSpatialTorus l).Site) :
    permSite timeAxisPerm (novSiteOfTimeSpace3 l t s) = novSiteOfTimeSpace l t s := by
  unfold novSiteOfTimeSpace3
  exact (permSiteEquiv timeAxisPerm l).right_inv (novSiteOfTimeSpace l t s)

/-- Native `YM.timeAxis = 3` spatial-slice restriction on November's 4D configuration space at
legal slice `t`, defined directly via `permCfgEquiv timeAxisPerm l` + `novSliceCfg`. -/
def novTime3SliceCfg (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l) :
    SpatialConfig (NovSpatialTorus l) :=
  novSliceCfg l t (permCfgEquiv timeAxisPerm l U)

/-- Native `YM.timeAxis = 3` temporal-link slice restriction on November's 4D configuration space
at legal slice `t`, defined directly via `permCfgEquiv timeAxisPerm l` + `novTemporalSliceCfg`. -/
def novTime3TemporalSliceCfg (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l) :
    GaugeGroup (NovSpatialTorus l) :=
  novTemporalSliceCfg l t (permCfgEquiv timeAxisPerm l U)

/-- Explicit coordinate formula: `novTime3SliceCfg l t U` literally reads the spatial links
`μ = d.castSucc ∈ {0, 1, 2}` on the hyperplane `x 3 = t`. -/
theorem novTime3SliceCfg_apply (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l)
    (e : (NovSpatialTorus l).Edge) :
    novTime3SliceCfg l t U e =
      suTwoEquivSU2Mat (U (novSiteOfTimeSpace3 l t e.1, e.2.castSucc)) := by
  unfold novTime3SliceCfg
  rw [novSliceCfg_apply, permCfgEquivG_apply, permLink_symm_apply, timeAxisPerm_symm_spatialAxis]
  rfl

/-- Explicit coordinate formula: `novTime3TemporalSliceCfg l t U` literally reads the positive
`μ = 3` (`YM.timeAxis`) links from `x 3 = t` to `x 3 = t + 1`. -/
theorem novTime3TemporalSliceCfg_apply (l : ℕ+) (t : Fin l.val) (U : YM.Wilson.Config NovSUtwo l)
    (s : (NovSpatialTorus l).Site) :
    novTime3TemporalSliceCfg l t U s =
      suTwoEquivSU2Mat (U (novSiteOfTimeSpace3 l t s, YM.timeAxis)) := by
  unfold novTime3TemporalSliceCfg
  rw [novTemporalSliceCfg_apply, permCfgEquivG_apply, permLink_symm_apply, timeAxisPerm_symm_timeAxis]
  rfl

/-- Native `YM.timeAxis = 3` single-slice (`d_slab = 0`) bounded measurable mark on November's
4D configuration space. -/
def novTime3SliceMark (l : ℕ+) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  f (novTime3SliceCfg l t U)

/-- Native `YM.timeAxis = 3` two-slice (`d_slab = 1`, one temporal step along `μ = 3`) bounded
measurable mark on November's 4D configuration space. -/
def novTime3TwoSliceMark (l : ℕ+) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (U : YM.Wilson.Config NovSUtwo l) : ℝ :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  F.toFun (novTime3SliceCfg l t U) (novTime3TemporalSliceCfg l t U)
    (novTime3SliceCfg l (t + 1) U)

theorem novTime3SliceMark_eq_comp (l : ℕ+) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (U : YM.Wilson.Config NovSUtwo l) :
    novTime3SliceMark l t f U = novSliceMark l t f (permCfgEquiv timeAxisPerm l U) := rfl

theorem novTime3TwoSliceMark_eq_comp (l : ℕ+) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (U : YM.Wilson.Config NovSUtwo l) :
    novTime3TwoSliceMark l t F U = novTwoSliceMark l t F (permCfgEquiv timeAxisPerm l U) := rfl

/-- **4D Gauge Invariance of `novTime3SliceMark`:** invariant under every 4D lattice gauge
transformation in November. -/
theorem novTime3SliceMark_gaugeInvariant (l : ℕ+) (hl : 3 ≤ l.val) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) :
    YM.Lattice.GaugeInvariant (novTime3SliceMark l t f) :=
  gaugeInvariant_comp_permCfgEquivG timeAxisPerm l (novSliceMark_gaugeInvariant l hl t f hf)

/-- **4D Gauge Invariance of `novTime3TwoSliceMark`:** invariant under every 4D lattice gauge
transformation in November. -/
theorem novTime3TwoSliceMark_gaugeInvariant (l : ℕ+) (hl : 3 ≤ l.val) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F) :
    YM.Lattice.GaugeInvariant (novTime3TwoSliceMark l t F) :=
  gaugeInvariant_comp_permCfgEquivG timeAxisPerm l (novTwoSliceMark_gaugeInvariant l hl t F hF)

/-- **Axis-3 Single-Slice (`d_slab = 0`) Marked-Transfer Trace Ratio on `YM.Wilson.law` (`L ≥ 3`, `0 ≤ β`):**
arbitrary cyclic-ordered `0 ≤ t₁ < t₂ < L` along `YM.timeAxis = 3` with explicit integrated
Polyakov seam on axis `3`. -/
theorem novWilsonLaw_time3_twoPoint_sliceMark_eq_perNum_div_Zth (l : ℕ+) (hl : 3 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    {t₁ t₂ : Fin l.val} (ht : t₁ < t₂) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTime3SliceMark l t₁ f U * novTime3SliceMark l t₂ f U ∂(YM.Wilson.law NovSUtwo l β) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (sliceMulWeights (NovSpatialTorus l) hβ f hf)
        (l.val : ℝ) ((t₂.val - t₁.val : ℕ) : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hrew := wilsonLaw_integral_permCfgEquiv timeAxisPerm l β
    (fun W => novSliceMark l t₁ f W * novSliceMark l t₂ f W)
  change ∫ U, novSliceMark l t₁ f (permCfgEquiv timeAxisPerm l U) *
      novSliceMark l t₂ f (permCfgEquiv timeAxisPerm l U) ∂(YM.Wilson.law NovSUtwo l β) = _
  rw [hrew]
  exact novWilsonLaw_twoPoint_sliceMark_eq_perNum_div_Zth l hl hβ E f hf ht

/-- **Public `YangMills.wilsonLaw` Axis-3 Single-Slice (`d_slab = 0`) Marked-Transfer Identity (`L ≥ 3`, `0 ≤ β`).** -/
theorem yangMills_wilsonLaw_time3_twoPoint_sliceMark_eq_perNum_div_Zth
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f)
    {t₁ t₂ : Fin l.val} (ht : t₁ < t₂) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTime3SliceMark l t₁ f (hg ▸ U) * novTime3SliceMark l t₂ f (hg ▸ U)
        ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (sliceMulWeights (NovSpatialTorus l) hβ f hf)
        (l.val : ℝ) ((t₂.val - t₁.val : ℕ) : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hcast : ∀ {G : YM.Gauge} (hG : G = NovSUtwo),
      ∫ U, novTime3SliceMark l t₁ f (hG ▸ U) * novTime3SliceMark l t₂ f (hG ▸ U)
          ∂(YM.Wilson.law G l β) =
        ∫ U, novTime3SliceMark l t₁ f U * novTime3SliceMark l t₂ f U
          ∂(YM.Wilson.law NovSUtwo l β) := by
    intro G hG; subst hG; rfl
  rw [YangMills.law_eq l β]
  change ∫ U : YM.Wilson.Config g.core l,
      novTime3SliceMark l t₁ f (hg ▸ U) * novTime3SliceMark l t₂ f (hg ▸ U)
        ∂(YM.Wilson.law g.core l β) = _
  rw [hcast hg]
  exact novWilsonLaw_time3_twoPoint_sliceMark_eq_perNum_div_Zth l hl hβ E f hf ht

/-- **Axis-3 Zero-Separation (`t₁ = t₂`) Single-Slice Endpoint & Nonnegative `ker(T)` Split (`L ≥ 3`, `0 ≤ β`).** -/
theorem novWilsonLaw_time3_sameSlice_sliceMark_eq_perNum_add_ker_div_Zth
    (l : ℕ+) (hl : 3 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (hf : IsGaugeInvariantObs (NovSpatialTorus l) f) (t : Fin l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    let w := sliceMulWeights (NovSpatialTorus l) hβ f hf
    let M := sliceMulPhysOp (NovSpatialTorus l) f hf
    ∫ U, (novTime3SliceMark l t f U) ^ 2 ∂(YM.Wilson.law NovSUtwo l β) =
      (BridgeTwoMarkedThermalToVacuum.perNum
          (physExcitationEnergy (NovSpatialTorus l) hβ E) w (l.val : ℝ) 0 +
        ∑' i : physPosIdx (NovSpatialTorus l) hβ,
          Real.exp (-((l.val : ℝ) * physExcitationEnergy (NovSpatialTorus l) hβ E i)) *
            (‖M (physEigenvec (NovSpatialTorus l) hβ i.1)‖ ^ 2 -
              BridgeTwoMarkedThermalToVacuum.col w i)) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  dsimp only
  have hrew := wilsonLaw_integral_permCfgEquiv timeAxisPerm l β
    (fun W => (novSliceMark l t f W) ^ 2)
  change ∫ U, (novSliceMark l t f (permCfgEquiv timeAxisPerm l U)) ^ 2
      ∂(YM.Wilson.law NovSUtwo l β) = _
  rw [hrew]
  exact novWilsonLaw_sameSlice_sliceMark_eq_perNum_add_ker_div_Zth l hl hβ E f hf t

/-- **Axis-3 Two-Slice (`d_slab = 1`) Reflected-Adjoint Marked-Transfer Identity on `YM.Wilson.law` (`L ≥ 4`, `0 ≤ β`).** -/
theorem novWilsonLaw_time3_twoSliceMark_eq_perNum_div_Zth (l : ℕ+) (hl : 4 ≤ l.val)
    {β : ℝ} (hβ : 0 ≤ β) (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F)
    (t₁ : Fin l.val) {t : ℕ} (ht : 1 ≤ t) (htL : t + 2 < l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTime3TwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
          novTime3TwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F U
        ∂(YM.Wilson.law NovSUtwo l β) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (twoSliceMarkWeights (NovSpatialTorus l) hβ E F hF)
        ((l.val - 2 : ℕ) : ℝ) (t : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hrew := wilsonLaw_integral_permCfgEquiv timeAxisPerm l β
    (fun W =>
      novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) W *
        novTwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F W)
  change ∫ U,
      novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) (permCfgEquiv timeAxisPerm l U) *
        novTwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F (permCfgEquiv timeAxisPerm l U)
      ∂(YM.Wilson.law NovSUtwo l β) = _
  rw [hrew]
  exact novWilsonLaw_twoSliceMark_eq_perNum_div_Zth l hl hβ E F hF t₁ ht htL

/-- **Public `YangMills.wilsonLaw` Axis-3 Two-Slice (`d_slab = 1`) Marked-Transfer Identity (`L ≥ 4`, `0 ≤ β`).** -/
theorem yangMills_wilsonLaw_time3_twoSliceMark_eq_perNum_div_Zth
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 4 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F)
    (t₁ : Fin l.val) {t : ℕ} (ht : 1 ≤ t) (htL : t + 2 < l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    ∫ U, novTime3TwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) (hg ▸ U) *
          novTime3TwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F (hg ▸ U)
        ∂(YangMills.wilsonLaw g l β g.core.probHaar) =
      BridgeTwoMarkedThermalToVacuum.perNum
        (physExcitationEnergy (NovSpatialTorus l) hβ E)
        (twoSliceMarkWeights (NovSpatialTorus l) hβ E F hF)
        ((l.val - 2 : ℕ) : ℝ) (t : ℝ) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  have hcast : ∀ {G : YM.Gauge} (hG : G = NovSUtwo),
      ∫ U, novTime3TwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) (hG ▸ U) *
            novTime3TwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F (hG ▸ U)
          ∂(YM.Wilson.law G l β) =
        ∫ U, novTime3TwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
            novTime3TwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F U
          ∂(YM.Wilson.law NovSUtwo l β) := by
    intro G hG; subst hG; rfl
  rw [YangMills.law_eq l β]
  change ∫ U : YM.Wilson.Config g.core l,
      novTime3TwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) (hg ▸ U) *
        novTime3TwoSliceMark l (t₁ + ⟨t + 1, by omega⟩) F (hg ▸ U)
      ∂(YM.Wilson.law g.core l β) = _
  rw [hcast hg]
  exact novWilsonLaw_time3_twoSliceMark_eq_perNum_div_Zth l hl hβ E F hF t₁ ht htL

/-- **Axis-3 Zero-Separation (`t = 0`) Two-Slice (`d_slab = 1`) Endpoint & `ker(T)` Parseval Split (`L ≥ 4`, `0 ≤ β`).** -/
theorem novWilsonLaw_time3_twoSliceMark_zeroSep_eq_perNum_add_ker_div_Zth
    (l : ℕ+) (hl : 4 ≤ l.val) {β : ℝ} (hβ : 0 ≤ β)
    (E : PrincipalEigenpair (NovSpatialTorus l) β)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (hF : IsTwoSliceGaugeInvariant (NovSpatialTorus l) F) (t₁ : Fin l.val) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    let w := twoSliceMarkWeights (NovSpatialTorus l) hβ E F hF
    let A_norm := markedStepNormPhysOp (NovSpatialTorus l) β E F hF
    ∫ U, novTime3TwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) U *
          novTime3TwoSliceMark l (t₁ + 1) F U
        ∂(YM.Wilson.law NovSUtwo l β) =
      (BridgeTwoMarkedThermalToVacuum.perNum
          (physExcitationEnergy (NovSpatialTorus l) hβ E) w ((l.val - 2 : ℕ) : ℝ) 0 +
        ∑' i : physPosIdx (NovSpatialTorus l) hβ,
          Real.exp (-(((l.val - 2 : ℕ) : ℝ) * physExcitationEnergy (NovSpatialTorus l) hβ E i)) *
            (‖A_norm (physEigenvec (NovSpatialTorus l) hβ i.1)‖ ^ 2 -
              BridgeTwoMarkedThermalToVacuum.col w i)) /
      (full4DPeriodicWilsonPartition (NovSpatialTorus l) β l.val / E.r0 ^ l.val) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  dsimp only
  have hrew := wilsonLaw_integral_permCfgEquiv timeAxisPerm l β
    (fun W =>
      novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) W *
        novTwoSliceMark l (t₁ + 1) F W)
  change ∫ U,
      novTwoSliceMark l t₁ (reflectTwoSliceMark (NovSpatialTorus l) F) (permCfgEquiv timeAxisPerm l U) *
        novTwoSliceMark l (t₁ + 1) F (permCfgEquiv timeAxisPerm l U)
      ∂(YM.Wilson.law NovSUtwo l β) = _
  rw [hrew]
  exact novWilsonLaw_twoSliceMark_zeroSep_eq_perNum_add_ker_div_Zth l hl hβ E F hF t₁

-- ============================================================================
-- Section 3: Exact Reflection Conjugation & Concrete Reflected Insertion Identity
-- ============================================================================

/-- Axis-`0` site reflection (exact analogue of `YangMills.Wilson.timeMirror` on `timeAxis = 0`). -/
def time0Mirror {l : ℕ+} (x : YM.Lattice.Site l) : YM.Lattice.Site l :=
  fun i => if i = timeAxis then -x i else x i

/-- Axis-`0` link reflection (exact analogue of `YangMills.Wilson.timeMirrorLinks` on `timeAxis = 0`):
spatial links (`e.2 ≠ 0`) are reflected without inversion; temporal links (`e.2 = 0`) are
inverted and base-shifted by `-step 0`. -/
def time0MirrorLinks {G : YM.Gauge} {l : ℕ+} (U : YM.Wilson.Config G l) : YM.Wilson.Config G l :=
  fun e => if e.2 = timeAxis
    then (U (time0Mirror e.1 - YM.Lattice.step e.2, e.2))⁻¹
    else U (time0Mirror e.1, e.2)

/-- Axis-`3` link reflection on any `YM.Gauge`, matching `YangMills.Wilson.timeMirrorLinks`
and `YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0`. -/
def novTime3MirrorLinks {G : YM.Gauge} {l : ℕ+} (U : YM.Wilson.Config G l) :
    YM.Wilson.Config G l :=
  fun e => if e.2 = YM.timeAxis
    then (U (YangMills.Wilson.timeMirror e.1 - YM.Lattice.step e.2, e.2))⁻¹
    else U (YangMills.Wilson.timeMirror e.1, e.2)

/-- `novTime3MirrorLinks` coincides literally with `YangMills.Wilson.timeMirrorLinks`. -/
theorem novTime3MirrorLinks_eq_timeMirrorLinks {g : YangMills.GaugeGroup} {l : ℕ+}
    (U : YangMills.Configuration g l) :
    novTime3MirrorLinks (G := g.core) U = YangMills.Wilson.timeMirrorLinks (g := g) U := by
  funext ⟨x, μ⟩
  rfl

/-- `novTime3MirrorLinks` coincides literally with `YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0`. -/
theorem novTime3MirrorLinks_eq_pull {G : YM.Gauge} {l : ℕ+} (U : YM.Wilson.Config G l) :
    novTime3MirrorLinks U = YM.Lattice.pull (YM.Signed.mirror YM.timeAxis) 0 U := by
  funext ⟨x, μ⟩
  simp only [novTime3MirrorLinks, YM.Lattice.pull, YM.Lattice.posDir, YM.Lattice.Step.rotate,
    YM.Lattice.Step.read, YM.Lattice.Step.used]
  rw [affine_mirror_timeAxis_eq_timeMirror]
  simp only [YM.Signed.mirror, Equiv.refl_apply, Bool.false_xor]
  by_cases hμ : μ = YM.timeAxis
  · subst hμ
    simp only [decide_true, ↓reduceIte]
  · have hne : YM.timeAxis ≠ μ := Ne.symm hμ
    simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, hμ]

/-- Exact site-reflection conjugation under `timeAxisPerm`:
`permSite timeAxisPerm (timeMirror x) = time0Mirror (permSite timeAxisPerm x)`. -/
theorem permSite_timeAxisPerm_timeMirror {l : ℕ+} (x : YM.Lattice.Site l) :
    permSite timeAxisPerm (YangMills.Wilson.timeMirror x) =
      time0Mirror (permSite timeAxisPerm x) := by
  funext μ
  simp only [permSite, YangMills.Wilson.timeMirror, time0Mirror]
  by_cases h : μ = timeAxis
  · subst h
    simp
  · have h' : timeAxisPerm.symm μ ≠ YM.timeAxis := by
      intro heq
      exact h (by rw [← timeAxisPerm_timeAxis, ← heq, Equiv.apply_symm_apply])
    simp [h, h']

/-- Inverse site-reflection conjugation under `timeAxisPerm.symm`. -/
theorem permSite_timeAxisPerm_symm_time0Mirror {l : ℕ+} (y : YM.Lattice.Site l) :
    permSite timeAxisPerm.symm (time0Mirror y) =
      YangMills.Wilson.timeMirror (permSite timeAxisPerm.symm y) := by
  apply (permSiteEquiv timeAxisPerm l).injective
  simp only [permSiteEquiv_apply]
  rw [permSite_timeAxisPerm_timeMirror]
  have h1 : permSite timeAxisPerm (permSite timeAxisPerm.symm (time0Mirror y)) = time0Mirror y :=
    (permSiteEquiv timeAxisPerm l).right_inv (time0Mirror y)
  have h2 : permSite timeAxisPerm (permSite timeAxisPerm.symm y) = y :=
    (permSiteEquiv timeAxisPerm l).right_inv y
  rw [h1, h2]

/-- **Exact Link-Reflection Conjugation (`YM.timeAxis = 3` ↔ Canonical Axis `0`):**
`permCfgEquivG timeAxisPerm l (novTime3MirrorLinks U) = time0MirrorLinks (permCfgEquivG timeAxisPerm l U)`. -/
theorem permCfgEquivG_timeAxisPerm_novTime3MirrorLinks {G : YM.Gauge} (l : ℕ+)
    (U : YM.Wilson.Config G l) :
    permCfgEquivG timeAxisPerm l (novTime3MirrorLinks U) =
      time0MirrorLinks (permCfgEquivG timeAxisPerm l U) := by
  funext ⟨y, ν⟩
  rw [permCfgEquivG_apply, permLink_symm_apply]
  unfold novTime3MirrorLinks time0MirrorLinks
  by_cases hν : ν = timeAxis
  · subst hν
    simp only [↓reduceIte, timeAxisPerm_symm_timeAxis]
    rw [← permSite_timeAxisPerm_symm_time0Mirror y,
      ← timeAxisPerm_symm_timeAxis,
      ← permSite_sub_step timeAxisPerm.symm (time0Mirror y) timeAxis,
      permCfgEquivG_apply, permLink_symm_apply]
  · have hν' : timeAxisPerm.symm ν ≠ YM.timeAxis := by
      intro heq
      exact hν (by rw [← timeAxisPerm_timeAxis, ← heq, Equiv.apply_symm_apply])
    simp only [hν, hν', ↓reduceIte]
    rw [← permSite_timeAxisPerm_symm_time0Mirror y, permCfgEquivG_apply, permLink_symm_apply]

/-- Specialization of link-reflection conjugation to `YangMills.Wilson.timeMirrorLinks`. -/
theorem permCfgEquivG_timeAxisPerm_timeMirrorLinks {g : YangMills.GaugeGroup} (l : ℕ+)
    (U : YangMills.Configuration g l) :
    permCfgEquivG (G := g.core) timeAxisPerm l (YangMills.Wilson.timeMirrorLinks (g := g) U) =
      time0MirrorLinks (permCfgEquivG (G := g.core) timeAxisPerm l U) := by
  rw [← novTime3MirrorLinks_eq_timeMirrorLinks]
  exact permCfgEquivG_timeAxisPerm_novTime3MirrorLinks (G := g.core) l U

/-- Inverse-direction conjugation:
`(permCfgEquivG timeAxisPerm l).symm (time0MirrorLinks W) = novTime3MirrorLinks ((permCfgEquivG timeAxisPerm l).symm W)`. -/
theorem permCfgEquivG_timeAxisPerm_symm_time0MirrorLinks {G : YM.Gauge} (l : ℕ+)
    (W : YM.Wilson.Config G l) :
    (permCfgEquivG timeAxisPerm l).symm (time0MirrorLinks W) =
      novTime3MirrorLinks ((permCfgEquivG timeAxisPerm l).symm W) := by
  apply (permCfgEquivG timeAxisPerm l).injective
  rw [MeasurableEquiv.apply_symm_apply, permCfgEquivG_timeAxisPerm_novTime3MirrorLinks,
    MeasurableEquiv.apply_symm_apply]

private lemma time0Mirror_novSiteOfTimeSpace (l : ℕ+) (t : Fin l.val)
    (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    time0Mirror (novSiteOfTimeSpace l t s) = novSiteOfTimeSpace l (-t) s := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (siteEquiv l).injective
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply]
  funext μ
  have h1 : siteEquiv l (time0Mirror ((siteEquiv l).symm ((siteSplitEquiv l).symm (t, s)))) μ =
      (ZMod.finEquiv l.val).symm
        (time0Mirror ((siteEquiv l).symm ((siteSplitEquiv l).symm (t, s))) μ) := rfl
  rw [h1]
  fin_cases μ
  · change (ZMod.finEquiv l.val).symm (-(ZMod.finEquiv l.val t)) = -t
    rw [← map_neg, RingEquiv.symm_apply_apply]
  · have hne : (⟨1, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [time0Mirror, hne, ↓reduceIte]
    exact (ZMod.finEquiv l.val).symm_apply_apply _
  · have hne : (⟨2, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [time0Mirror, hne, ↓reduceIte]
    exact (ZMod.finEquiv l.val).symm_apply_apply _
  · have hne : (⟨3, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [time0Mirror, hne, ↓reduceIte]
    exact (ZMod.finEquiv l.val).symm_apply_apply _

private lemma novSiteOfTimeSpace_sub_time (l : ℕ+) (t : Fin l.val)
    (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSiteOfTimeSpace l (-t) s - YM.Lattice.step timeAxis =
      novSiteOfTimeSpace l (-(t + 1)) s := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (siteEquiv l).injective
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply]
  funext μ
  have h1 : siteEquiv l ((siteEquiv l).symm ((siteSplitEquiv l).symm (-t, s)) -
      YM.Lattice.step timeAxis) μ =
      (ZMod.finEquiv l.val).symm
        (((siteEquiv l).symm ((siteSplitEquiv l).symm (-t, s)) μ) -
          (YM.Lattice.step timeAxis : YM.Lattice.Site l) μ) := rfl
  rw [h1]
  fin_cases μ
  · change (ZMod.finEquiv l.val).symm ((ZMod.finEquiv l.val (-t)) - 1) = -(t + 1)
    rw [show (1 : ZMod l.val) = ZMod.finEquiv l.val 1 from (map_one (ZMod.finEquiv l.val)).symm,
      ← map_sub, RingEquiv.symm_apply_apply]
    abel
  · have hne : (⟨1, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [YM.Lattice.step_apply, hne, ↓reduceIte, sub_zero]
    exact (ZMod.finEquiv l.val).symm_apply_apply _
  · have hne : (⟨2, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [YM.Lattice.step_apply, hne, ↓reduceIte, sub_zero]
    exact (ZMod.finEquiv l.val).symm_apply_apply _
  · have hne : (⟨3, by decide⟩ : Fin 4) ≠ timeAxis := by decide
    simp only [YM.Lattice.step_apply, hne, ↓reduceIte, sub_zero]
    exact (ZMod.finEquiv l.val).symm_apply_apply _

/-- Axis-`0` link reflection maps slice `t` to slice `-t`. -/
theorem novSliceCfg_time0MirrorLinks (l : ℕ+) (t : Fin l.val)
    (W : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSliceCfg l t (time0MirrorLinks W) = novSliceCfg l (-t) W := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext ⟨s, d⟩
  rw [novSliceCfg_apply, novSliceCfg_apply]
  have hne : spatialAxis d ≠ timeAxis := by fin_cases d <;> decide
  simp only [time0MirrorLinks, hne, ↓reduceIte]
  rw [time0Mirror_novSiteOfTimeSpace l t s]

/-- Axis-`0` link reflection maps temporal links on `t → t + 1` to inverted temporal links
on `-(t + 1) → -t`. -/
theorem novTemporalSliceCfg_time0MirrorLinks (l : ℕ+) (t : Fin l.val)
    (W : YM.Wilson.Config NovSUtwo l) (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTemporalSliceCfg l t (time0MirrorLinks W) s =
      (novTemporalSliceCfg l (-(t + 1)) W s)⁻¹ := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rw [novTemporalSliceCfg_apply, novTemporalSliceCfg_apply]
  simp only [time0MirrorLinks, ↓reduceIte, map_inv]
  rw [time0Mirror_novSiteOfTimeSpace l t s, novSiteOfTimeSpace_sub_time l t s]

/-- **Reflected Single-Slice (`d_slab = 0`) Insertion Identity on `YM.timeAxis = 3`:**
pulling `novTime3SliceMark l t f` back by `novTime3MirrorLinks` moves the slice from `t` to `-t`. -/
theorem novTime3SliceMark_novTime3MirrorLinks (l : ℕ+) (t : Fin l.val)
    (f : BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)))
    (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTime3SliceMark l t f (novTime3MirrorLinks U) =
      novTime3SliceMark l (-t) f U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  unfold novTime3SliceMark novTime3SliceCfg
  rw [permCfgEquivG_timeAxisPerm_novTime3MirrorLinks, novSliceCfg_time0MirrorLinks]

/-- **Reflected Two-Slice (`d_slab = 1`) Insertion Identity on `YM.timeAxis = 3`:**
pulling `novTime3TwoSliceMark l t F` back by `novTime3MirrorLinks` yields literally the
reflected-adjoint mark `reflectTwoSliceMark (NovSpatialTorus l) F` at step `-(t + 1) → -t`! -/
theorem novTime3TwoSliceMark_novTime3MirrorLinks (l : ℕ+) (t : Fin l.val)
    (F : BoundedTwoSliceMark (NovSpatialTorus l))
    (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTime3TwoSliceMark l t F (novTime3MirrorLinks U) =
      novTime3TwoSliceMark l (-(t + 1)) (reflectTwoSliceMark (NovSpatialTorus l) F) U := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  unfold novTime3TwoSliceMark novTime3SliceCfg novTime3TemporalSliceCfg
  rw [permCfgEquivG_timeAxisPerm_novTime3MirrorLinks,
    novSliceCfg_time0MirrorLinks l t,
    novSliceCfg_time0MirrorLinks l (t + 1)]
  have hv : novTemporalSliceCfg l t (time0MirrorLinks (permCfgEquiv timeAxisPerm l U)) =
      fun s => (novTemporalSliceCfg l (-(t + 1)) (permCfgEquiv timeAxisPerm l U) s)⁻¹ :=
    funext (novTemporalSliceCfg_time0MirrorLinks l t (permCfgEquiv timeAxisPerm l U))
  rw [hv]
  have ht' : -(t + 1) + 1 = -t := by abel
  simp only [reflectTwoSliceMark, ht']

/-- Concrete gauge-invariant spatial `xy`-plaquette mark (`d_slab = 0`, in axes `(0, 1)` on
`YM.timeAxis = 3`), with uniform bound `1`. -/
def spatialPlaqMark (l : ℕ+) (s : (NovSpatialTorus l).Site) :
    BoundedMeasurableObs (SpatialConfig (NovSpatialTorus l)) where
  toFun x := halfReTr (MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy (NovSpatialTorus l) x (s, 0))
  measurable' := by
    have h1 : Measurable (fun x : SpatialConfig (NovSpatialTorus l) => x (s, 0)) :=
      measurable_pi_apply _
    have h2 : Measurable (fun x : SpatialConfig (NovSpatialTorus l) =>
        x ((NovSpatialTorus l).dst (s, 0), 1)) := measurable_pi_apply _
    have h3 : Measurable (fun x : SpatialConfig (NovSpatialTorus l) =>
        (x ((NovSpatialTorus l).dst (s, 1), 0))⁻¹) := (measurable_pi_apply _).inv
    have h4 : Measurable (fun x : SpatialConfig (NovSpatialTorus l) =>
        (x (s, 1))⁻¹) := (measurable_pi_apply _).inv
    exact continuous_halfReTr.measurable.comp (((h1.mul h2).mul h3).mul h4)
  bounded' := ⟨1, fun x => abs_le.mpr (halfReTr_mem_Icc _)⟩

/-- `spatialPlaqMark l s` is strictly gauge-invariant on the 3D spatial slice. -/
theorem spatialPlaqMark_gaugeInvariant (l : ℕ+) (s : (NovSpatialTorus l).Site) :
    IsGaugeInvariantObs (NovSpatialTorus l) (spatialPlaqMark l s) := by
  intro g x
  change halfReTr (MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy
      (NovSpatialTorus l) (gaugeAct (NovSpatialTorus l) g x) (s, 0)) =
    halfReTr (MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy
      (NovSpatialTorus l) x (s, 0))
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rcases s with ⟨a, b, c⟩
  unfold MathIR.YM.CanonicalTransferOperatorVacuum.plaqHolonomy gaugeAct
  have hprod :
      (g (a, b, c) * x ((a, b, c), 0) * (g (a + 1, b, c))⁻¹) *
        (g (a + 1, b, c) * x ((a + 1, b, c), 1) * (g (a + 1, b + 1, c))⁻¹) *
        (g (a, b + 1, c) * x ((a, b + 1, c), 0) * (g (a + 1, b + 1, c))⁻¹)⁻¹ *
        (g (a, b, c) * x ((a, b, c), 1) * (g (a, b + 1, c))⁻¹)⁻¹ =
      g (a, b, c) *
        (x ((a, b, c), 0) * x ((a + 1, b, c), 1) *
          (x ((a, b + 1, c), 0))⁻¹ * (x ((a, b, c), 1))⁻¹) *
        (g (a, b, c))⁻¹ := by
    simp [mul_assoc]
  change halfReTr ((g (a, b, c) * x ((a, b, c), 0) * (g (a + 1, b, c))⁻¹) *
      (g (a + 1, b, c) * x ((a + 1, b, c), 1) * (g (a + 1, b + 1, c))⁻¹) *
      (g (a, b + 1, c) * x ((a, b + 1, c), 0) * (g (a + 1, b + 1, c))⁻¹)⁻¹ *
      (g (a, b, c) * x ((a, b, c), 1) * (g (a, b + 1, c))⁻¹)⁻¹) = _
  rw [hprod, halfReTr_conj]
  rfl

private lemma novSiteOfTimeSpace3_add_spatial (l : ℕ+) (hl : 3 ≤ l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) (d : Fin 3) :
    novSiteOfTimeSpace3 l t s + YM.Lattice.step d.castSucc =
      novSiteOfTimeSpace3 l t ((NovSpatialTorus l).dst (s, d)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (permSiteEquiv timeAxisPerm l).injective
  simp only [permSiteEquiv_apply]
  rw [permSite_add_step, timeAxisPerm_spatial, permSite_timeAxisPerm_novSiteOfTimeSpace3,
    permSite_timeAxisPerm_novSiteOfTimeSpace3]
  apply (siteEquiv l).injective
  rw [siteEquiv_add_step l hl]
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (siteSplitEquiv l).injective
  simpa using siteSplitEquiv_shiftSite_spatial l hl ((siteSplitEquiv l).symm (t, s)) d

private lemma novSiteOfTimeSpace3_add_time (l : ℕ+) (hl : 3 ≤ l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novSiteOfTimeSpace3 l t s + YM.Lattice.step YM.timeAxis =
      novSiteOfTimeSpace3 l (t + 1) s := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  apply (permSiteEquiv timeAxisPerm l).injective
  simp only [permSiteEquiv_apply]
  rw [permSite_add_step, timeAxisPerm_timeAxis, permSite_timeAxisPerm_novSiteOfTimeSpace3,
    permSite_timeAxisPerm_novSiteOfTimeSpace3]
  apply (siteEquiv l).injective
  rw [siteEquiv_add_step l hl]
  unfold novSiteOfTimeSpace
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (siteSplitEquiv l).injective
  simpa using siteSplitEquiv_shiftSite_time l hl ((siteSplitEquiv l).symm (t, s))

/-- **Concrete Spatial Plaquette Formula (`d_slab = 0`, axes `(0, 1)` on `YM.timeAxis = 3`):**
`novTime3SliceMark l t (spatialPlaqMark l s) U` is literally
`1 - NovSUtwo.price (YM.Lattice.faceValue U (novSiteOfTimeSpace3 l t s, ⟨(0, 1), by decide⟩))`. -/
theorem novTime3SliceMark_spatialPlaqMark_eq_price (l : ℕ+) (hl : 3 ≤ l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) (U : YM.Wilson.Config NovSUtwo l) :
    novTime3SliceMark l t (spatialPlaqMark l s) U =
      1 - NovSUtwo.price (YM.Lattice.faceValue U (novSiteOfTimeSpace3 l t s, ⟨(0, 1), by decide⟩)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rw [price_eq_one_sub_halfReTr, sub_sub_cancel]
  rw [faceValue_expand]
  simp only [map_mul, map_inv]
  rcases s with ⟨a, b, c⟩
  change halfReTr (novTime3SliceCfg l t U ((a, b, c), 0) *
      novTime3SliceCfg l t U ((a + 1, b, c), 1) *
      (novTime3SliceCfg l t U ((a, b + 1, c), 0))⁻¹ *
      (novTime3SliceCfg l t U ((a, b, c), 1))⁻¹) = _
  rw [novTime3SliceCfg_apply l t U ((a, b, c), 0),
    novTime3SliceCfg_apply l t U ((a + 1, b, c), 1),
    novTime3SliceCfg_apply l t U ((a, b + 1, c), 0),
    novTime3SliceCfg_apply l t U ((a, b, c), 1)]
  have h0 : novSiteOfTimeSpace3 l t (a, b, c) + YM.Lattice.step (0 : Fin 4) =
      novSiteOfTimeSpace3 l t (a + 1, b, c) :=
    novSiteOfTimeSpace3_add_spatial l hl t (a, b, c) 0
  have h1 : novSiteOfTimeSpace3 l t (a, b, c) + YM.Lattice.step (1 : Fin 4) =
      novSiteOfTimeSpace3 l t (a, b + 1, c) :=
    novSiteOfTimeSpace3_add_spatial l hl t (a, b, c) 1
  rw [h0, h1, mul_assoc, mul_assoc]
  rfl

/-- **Concrete Reflected Spatial Plaquette Identity (`d_slab = 0`):**
pulling the `xy`-plaquette mark back by `novTime3MirrorLinks` on axis `3` equals the exact
single-slice mark at slice `-t` in `WilsonMarkedTransfer`. -/
theorem novTime3SliceMark_spatialPlaqMark_timeMirrorLinks (l : ℕ+)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTime3SliceMark l t (spatialPlaqMark l s) (novTime3MirrorLinks U) =
      novSliceMark l (-t) (spatialPlaqMark l s) (permCfgEquiv timeAxisPerm l U) :=
  novTime3SliceMark_novTime3MirrorLinks l t (spatialPlaqMark l s) U

/-- **Concrete Temporal Plaquette Formula (`d_slab = 1`, axes `(0, 3)` on `YM.timeAxis = 3`):**
`novTime3TwoSliceMark l t (bareTemporalPlaquetteMark (NovSpatialTorus l) (s, 0)) U` is literally
`1 - NovSUtwo.price (YM.Lattice.faceValue U (novSiteOfTimeSpace3 l t s, ⟨(0, 3), by decide⟩))`. -/
theorem novTime3TwoSliceMark_bareTemporalPlaquette_eq_price (l : ℕ+) (hl : 3 ≤ l.val)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) (U : YM.Wilson.Config NovSUtwo l) :
    novTime3TwoSliceMark l t (bareTemporalPlaquetteMark (NovSpatialTorus l) (s, 0)) U =
      1 - NovSUtwo.price (YM.Lattice.faceValue U (novSiteOfTimeSpace3 l t s, ⟨(0, 3), by decide⟩)) := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  rw [price_eq_one_sub_halfReTr, sub_sub_cancel]
  rw [faceValue_expand]
  simp only [map_mul, map_inv]
  change halfReTr (novTime3SliceCfg l t U (s, 0) *
      novTime3TemporalSliceCfg l t U ((NovSpatialTorus l).dst (s, 0)) *
      (novTime3SliceCfg l (t + 1) U (s, 0))⁻¹ *
      (novTime3TemporalSliceCfg l t U s)⁻¹) = _
  rw [novTime3SliceCfg_apply l t U (s, 0),
    novTime3TemporalSliceCfg_apply l t U ((NovSpatialTorus l).dst (s, 0)),
    novTime3SliceCfg_apply l (t + 1) U (s, 0),
    novTime3TemporalSliceCfg_apply l t U s]
  have h0 : novSiteOfTimeSpace3 l t s + YM.Lattice.step (0 : Fin 4) =
      novSiteOfTimeSpace3 l t ((NovSpatialTorus l).dst (s, 0)) :=
    novSiteOfTimeSpace3_add_spatial l hl t s 0
  have h3 : novSiteOfTimeSpace3 l t s + YM.Lattice.step (3 : Fin 4) =
      novSiteOfTimeSpace3 l (t + 1) s :=
    novSiteOfTimeSpace3_add_time l hl t s
  rw [h0, h3, mul_assoc, mul_assoc]
  rfl

/-- **Concrete Reflected Temporal Plaquette Identity (`d_slab = 1`):**
pulling the `(0, 3)` temporal plaquette mark back by `novTime3MirrorLinks` on axis `3` equals the
exact reflected-adjoint mark `reflectTwoSliceMark _ (bareTemporalPlaquetteMark _ (s, 0))` at step
`-(t + 1) → -t` in `WilsonMarkedTransfer`. -/
theorem novTime3TwoSliceMark_bareTemporalPlaquette_timeMirrorLinks (l : ℕ+)
    (t : Fin l.val) (s : (NovSpatialTorus l).Site) (U : YM.Wilson.Config NovSUtwo l) :
    haveI : NeZero l.val := ⟨l.ne_zero⟩
    novTime3TwoSliceMark l t (bareTemporalPlaquetteMark (NovSpatialTorus l) (s, 0))
        (novTime3MirrorLinks U) =
      novTwoSliceMark l (-(t + 1))
        (reflectTwoSliceMark (NovSpatialTorus l)
          (bareTemporalPlaquetteMark (NovSpatialTorus l) (s, 0)))
        (permCfgEquiv timeAxisPerm l U) :=
  novTime3TwoSliceMark_novTime3MirrorLinks l t
    (bareTemporalPlaquetteMark (NovSpatialTorus l) (s, 0)) U

/-- Axis-`0` transported pullback of a pinned November `Family.O` insertion `C.O N p v o`,
where `d : ℕ` is the engineering field grade (`v : C.label d`), strictly separate from any
temporal slab width `d_slab`. -/
def familyOOnTime0 {G : YM.Gauge} (C : YM.Family G) (N p : ℕ) {d : ℕ}
    (v : C.label d) (o : YM.Lattice.Site (C.side N p))
    (W : YM.Wilson.Config G (C.side N p)) : ℂ :=
  C.O N p v o ((permCfgEquivG timeAxisPerm (C.side N p)).symm W)

theorem familyOOnTime0_comp_permCfgEquivG {G : YM.Gauge} (C : YM.Family G) (N p : ℕ) {d : ℕ}
    (v : C.label d) (o : YM.Lattice.Site (C.side N p))
    (U : YM.Wilson.Config G (C.side N p)) :
    familyOOnTime0 C N p v o (permCfgEquivG timeAxisPerm (C.side N p) U) = C.O N p v o U := by
  unfold familyOOnTime0
  rw [MeasurableEquiv.symm_apply_apply]

/-- Exact link-reflection transport for `Family.O`: applying `time0MirrorLinks` to the axis-`0`
transported insertion `familyOOnTime0 C N p v o` equals applying `YangMills.Wilson.timeMirrorLinks`
on axis `3` before transporting. -/
theorem familyOOnTime0_time0MirrorLinks_eq_timeMirrorLinks {g : YangMills.GaugeGroup}
    (C : YM.Family g.core) (N p : ℕ) {d : ℕ} (v : C.label d)
    (o : YM.Lattice.Site (C.side N p)) (U : YangMills.Configuration g (C.side N p)) :
    familyOOnTime0 C N p v o (time0MirrorLinks (permCfgEquivG (G := g.core) timeAxisPerm (C.side N p) U)) =
      C.O N p v o (YangMills.Wilson.timeMirrorLinks (g := g) U) := by
  unfold familyOOnTime0
  rw [← permCfgEquivG_timeAxisPerm_timeMirrorLinks (C.side N p) U,
    MeasurableEquiv.symm_apply_apply]

/-- **Exact `Family.O` OS-Adjoint Reflection Identity Across `timeAxisPerm`:**
connects `FamilyOFieldDictionary.familyO_os_adjoint_reflection` directly to the axis-`0`
reflected pullback `time0MirrorLinks` (keeping engineering field grade `d` strictly separate
from temporal slab width). -/
theorem familyOOnTime0_os_adjoint_reflection {g : YangMills.GaugeGroup} (C : YM.Family g.core)
    (hC : C.Makes) {N p d : ℕ} (hfit : C.ref d ≤ N) (v : C.label d)
    (o : YM.Lattice.Site (C.side N p)) (W : YangMills.Configuration g (C.side N p)) :
    familyOOnTime0 C N p (C.book.adj d YM.timeAxis v) (YangMills.Wilson.timeMirror o) W =
      star (familyOOnTime0 C N p v o (time0MirrorLinks W)) := by
  unfold familyOOnTime0
  rw [permCfgEquivG_timeAxisPerm_symm_time0MirrorLinks,
    novTime3MirrorLinks_eq_timeMirrorLinks]
  exact familyO_os_adjoint_reflection C hC hfit v o
    ((permCfgEquivG (G := g.core) timeAxisPerm (C.side N p)).symm W)

/-- Exact finite-Wilson expectation preservation for `familyOOnTime0`. -/
theorem familyOOnTime0_integral_eq {G : YM.Gauge} (C : YM.Family G) (N p : ℕ) {d : ℕ}
    (v : C.label d) (o : YM.Lattice.Site (C.side N p)) :
    ∫ W, familyOOnTime0 C N p v o W ∂(YM.Wilson.law G (C.side N p) (C.beta N p)) =
      ∫ U, C.O N p v o U ∂(YM.Wilson.law G (C.side N p) (C.beta N p)) := by
  rw [← wilsonLaw_integral_permCfgEquivG timeAxisPerm (C.side N p) (C.beta N p)
    (familyOOnTime0 C N p v o)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact familyOOnTime0_comp_permCfgEquivG C N p v o U

-- ============================================================================
-- Section 4: Explicit Scope & Orientation Contract
-- ============================================================================

/-!
## Shared Orientation & Scope Contract

- **Time axis identification:** November's `YM.timeAxis = 3` (`Fin.last 3`) maps to canonical
  `NovemberBridge.timeAxis = 0` via the cyclic 4-cycle `timeAxisPerm` (`3 ↦ 0`, `0 ↦ 1`, `1 ↦ 2`,
  `2 ↦ 3`; `Equiv.Perm.sign timeAxisPerm = -1`).
- **Positive links & spatial order:** `permSite_add_step` preserves positive link orientations in
  all four directions, and `(x, y, z) = (0, 1, 2)` maps identically in order to `(1, 2, 3)`.
- **Integrated Polyakov seam on axis `3`:** all Section 2 trace ratios carry the exact integrated
  Polyakov seam (`gaugeProjL2 S`, `P_phys`) along `YM.timeAxis = 3` with zero seam-free,
  spectral-gap, simplicity, or continuum-decay assumptions.
- **Grade vs. slab width:** engineering field grade `d` (`v : C.label d` in `Family.O`) is kept
  strictly separate from temporal slab width (`d_slab = 0` for `novTime3SliceMark`, `d_slab = 1`
  for `novTime3TwoSliceMark`, and `2 * R_d + 1` for thick `Family.O` stencils).
-/

end NovemberBridge

#print axioms NovemberBridge.permSite_add_step
#print axioms NovemberBridge.permCfgEquivG_gauge
#print axioms NovemberBridge.gaugeInvariant_comp_permCfgEquivG
#print axioms NovemberBridge.measurePreserving_permCfgEquiv_prior
#print axioms NovemberBridge.wilsonEnergy_permCfgEquiv
#print axioms NovemberBridge.measurePreserving_permCfgEquiv_wilsonLaw
#print axioms NovemberBridge.yangMills_wilsonLaw_map_permCfgEquiv
#print axioms NovemberBridge.wilsonLaw_integral_permCfgEquiv
#print axioms NovemberBridge.sign_timeAxisPerm
#print axioms NovemberBridge.novTime3SliceCfg_apply
#print axioms NovemberBridge.novTime3TemporalSliceCfg_apply
#print axioms NovemberBridge.novTime3SliceMark_gaugeInvariant
#print axioms NovemberBridge.novTime3TwoSliceMark_gaugeInvariant
#print axioms NovemberBridge.novWilsonLaw_time3_twoPoint_sliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.yangMills_wilsonLaw_time3_twoPoint_sliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.novWilsonLaw_time3_sameSlice_sliceMark_eq_perNum_add_ker_div_Zth
#print axioms NovemberBridge.novWilsonLaw_time3_twoSliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.yangMills_wilsonLaw_time3_twoSliceMark_eq_perNum_div_Zth
#print axioms NovemberBridge.novWilsonLaw_time3_twoSliceMark_zeroSep_eq_perNum_add_ker_div_Zth
#print axioms NovemberBridge.permCfgEquivG_timeAxisPerm_novTime3MirrorLinks
#print axioms NovemberBridge.permCfgEquivG_timeAxisPerm_timeMirrorLinks
#print axioms NovemberBridge.novTime3SliceMark_novTime3MirrorLinks
#print axioms NovemberBridge.novTime3TwoSliceMark_novTime3MirrorLinks
#print axioms NovemberBridge.spatialPlaqMark_gaugeInvariant
#print axioms NovemberBridge.novTime3SliceMark_spatialPlaqMark_eq_price
#print axioms NovemberBridge.novTime3SliceMark_spatialPlaqMark_timeMirrorLinks
#print axioms NovemberBridge.novTime3TwoSliceMark_bareTemporalPlaquette_eq_price
#print axioms NovemberBridge.novTime3TwoSliceMark_bareTemporalPlaquette_timeMirrorLinks
#print axioms NovemberBridge.familyOOnTime0_os_adjoint_reflection
#print axioms NovemberBridge.familyOOnTime0_integral_eq
