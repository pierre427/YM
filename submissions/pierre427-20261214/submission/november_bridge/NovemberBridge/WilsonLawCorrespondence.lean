import Mathlib.Data.ZMod.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Ring
import YM.Next.FOUNDATIONS.SU2
import YM.Wilson.Law
import YangMills.WilsonProof.WilsonBridge
import MathIR.YM.CanonicalSU2WilsonMeasure

/-!
# Exact Correspondence Between November and MLX2 Finite 4D `SU(2)` Wilson Laws

This module proves the exact measure-theoretic identification between the finite-volume
4D periodic `SU(2)` Wilson lattice probability law in the pinned November submission
(`YM.Wilson.law YM.Next.Foundations.SUtwo l β` and, via `YangMills.law_eq`,
`YangMills.wilsonLaw g l β g.core.probHaar` for any `YangMills.GaugeGroup` with
`g.core = YM.Next.Foundations.SUtwo`) and the canonical MLX2 4D periodic `SU(2)` Wilson
probability measure (`MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β`)
for every side length `l : ℕ+` with `3 ≤ l.val` and every real coupling `β : ℝ`:

1. **Section 1 — Exact `SU(2)` Group Isomorphism & Haar Transport (`SUtwo.El ≃ SU2Mat`):**
   - Flattens `YM.Next.Foundations.SUtwo.El` (determinant-one subtype of `U(2)`) into
     `MathIR.Bridge.CompactGroupOSInstantiation.SU2Mat` via an explicit group isomorphism
     `suTwoEquivSU2Mat : SUtwo.El ≃* SU2Mat`, homeomorphism `suTwoHomeomorphSU2Mat`, and
     measurable equivalence `suTwoMeasurableEquivSU2Mat`.
   - Proves the exact normalized-trace / half-trace identity
     `SUtwo.price u = 1 - halfReTr (suTwoEquivSU2Mat u)` and inversion invariance
     `halfReTr_inv : halfReTr g⁻¹ = halfReTr g`.
   - Transports normalized Haar measure via `su2Haar_unique`, proving
     `MeasurePreserving suTwoMeasurableEquivSU2Mat SUtwo.probHaar su2Haar` and its inverse.

2. **Section 2 — Isotropic 4D Torus & Configuration-Space Product-Haar Transport (`L ≥ 3`):**
   - Identifies November's periodic torus sites `Fin 4 → ZMod l.val` with MLX2's
     `Fin 4 → Fin l.val` via `ZMod.finEquiv`, yielding `siteEquiv`, `linkEquiv`,
     `plaqEquiv`, and the configuration-space measurable equivalence
     `cfgEquiv l : YM.Wilson.Config SUtwo l ≃ᵐ CanonicalSU2Wilson.GaugeConfig l.val`.
   - Proves `measurePreserving_cfgEquiv_prior`: `cfgEquiv l` transports November's
     product Haar measure `YM.Wilson.prior SUtwo l` to `CanonicalSU2Wilson.prodHaar l.val`.
   - Matches every oriented plaquette holonomy (`6 * l.val ^ 4` plaquettes) exactly,
     and records reversed-orientation trace invariance (`halfReTr_plaqHolonomy_rev`).

3. **Section 3 — Exact Normalized Finite Wilson Law Identity (`exp(-6 β L⁴)` Cancellation):**
   - Proves the pointwise action shift
     `-β * YM.Wilson.energy U = -(6 * β * L⁴) + wilsonAction L hl β (cfgEquiv l U)`
     and Boltzmann weight factorization
     `YM.Wilson.bare β U = Real.exp (-(6 * β * L⁴)) * wilsonWeight L hl β (cfgEquiv l U)`.
   - Proves exact partition-function factorization
     `YM.Wilson.partition SUtwo l β = Real.exp (-(6 * β * L⁴)) * wilsonZ L hl β`
     and exact cancellation of `Real.exp (-(6 * β * L⁴))` in the normalized density.
   - Proves `wilsonLaw_map_cfgEquiv`:
     `Measure.map (cfgEquiv l) (YM.Wilson.law SUtwo l β) = canonicalWilsonMeasure l.val hl β`,
     together with `yangMills_wilsonLaw_map_cfgEquiv` for `YangMills.wilsonLaw` via
     `YangMills.law_eq`.

4. **Section 4 — Literal Finite-Moment Pullback:**
   - Proves exact Bochner-integral pullback across `cfgEquiv l` for arbitrary observables
     (`wilson_integral_eq`), complex `YM.Wilson.moment` (`wilson_moment_eq`), finite
     products of observables (`wilson_finiteProduct_moment_eq`), finite products of
     plaquette half-traces (`wilson_plaquette_moment_eq`), and `YangMills.wilsonLaw`
     (`yangMills_wilsonLaw_integral_eq`).

`what_it_does_not_establish`:
  - Uses no spectral, simplicity, or continuum-limit assumptions.
  - Intentionally leaves positive direction, temporal seam, and Polyakov-seam transfer
    conventions for a later marked-transfer unit.
  - Establishes finite-volume lattice law equivalence only (`scope: "exploratory_research"`).
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge

open MeasureTheory Set
open scoped BigOperators ENNReal Topology
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.YM.CanonicalSU2Wilson

-- ============================================================================
-- Section 1: Exact `SU(2)` Group Isomorphism & Haar Transport
-- ============================================================================

/-- Abbrev for November's defining-representation `SU(2)` gauge group. -/
abbrev NovSUtwo : YM.Gauge := YM.Next.Foundations.SUtwo

/-- Flatten an element of November's `SUtwo.El` (determinant-one subtype of `U(2)`)
into MLX2's concrete `SU2Mat`. -/
def suTwoToSU2Mat (u : NovSUtwo.El) : SU2Mat where
  val := u.val.val
  unitary_right := u.val.property.2
  unitary_left := u.val.property.1
  det_eq_one := u.property

/-- Lift an element of MLX2's `SU2Mat` into November's `SUtwo.El`. -/
def su2MatToSUtwo (U : SU2Mat) : NovSUtwo.El :=
  ⟨⟨U.val, ⟨U.unitary_left, U.unitary_right⟩⟩, U.det_eq_one⟩

@[simp] theorem suTwoToSU2Mat_val (u : NovSUtwo.El) :
    (suTwoToSU2Mat u).val = NovSUtwo.mat u := rfl

@[simp] theorem su2MatToSUtwo_mat (U : SU2Mat) :
    NovSUtwo.mat (su2MatToSUtwo U) = U.val := rfl

/-- Exact group isomorphism `NovSUtwo.El ≃* SU2Mat`. -/
def suTwoEquivSU2Mat : NovSUtwo.El ≃* SU2Mat where
  toFun := suTwoToSU2Mat
  invFun := su2MatToSUtwo
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv U := by
    ext i j
    rfl
  map_mul' u v := by
    ext i j
    rfl

@[simp] theorem suTwoEquivSU2Mat_apply (u : NovSUtwo.El) :
    suTwoEquivSU2Mat u = suTwoToSU2Mat u := rfl

@[simp] theorem suTwoEquivSU2Mat_symm_apply (U : SU2Mat) :
    suTwoEquivSU2Mat.symm U = su2MatToSUtwo U := rfl

/-- Exact homeomorphism `NovSUtwo.El ≃ₜ SU2Mat` induced by the `2 × 2` complex matrix embedding. -/
def suTwoHomeomorphSU2Mat : NovSUtwo.El ≃ₜ SU2Mat where
  toEquiv := suTwoEquivSU2Mat.toEquiv
  continuous_toFun :=
    isInducing_su2Mat_val.continuous_iff.mpr NovSUtwo.continuous_mat
  continuous_invFun :=
    continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_su2Mat_val)

/-- Exact Borel measurable equivalence `NovSUtwo.El ≃ᵐ SU2Mat`. -/
def suTwoMeasurableEquivSU2Mat : NovSUtwo.El ≃ᵐ SU2Mat :=
  suTwoHomeomorphSU2Mat.toMeasurableEquiv

@[simp] theorem suTwoMeasurableEquivSU2Mat_apply (u : NovSUtwo.El) :
    suTwoMeasurableEquivSU2Mat u = suTwoEquivSU2Mat u := rfl

@[simp] theorem suTwoMeasurableEquivSU2Mat_symm_apply (U : SU2Mat) :
    suTwoMeasurableEquivSU2Mat.symm U = suTwoEquivSU2Mat.symm U := rfl

/-- Normalized trace identity: `halfReTr (suTwoEquivSU2Mat u) = (1/2) Re Tr_nov(u)`. -/
theorem halfReTr_suTwoEquivSU2Mat (u : NovSUtwo.El) :
    halfReTr (suTwoEquivSU2Mat u) = (NovSUtwo.mat u).trace.re / 2 := rfl

/-- Exact link between November's plaquette price `1 - (1/2) Re Tr(u)` and MLX2's `halfReTr`. -/
theorem price_eq_one_sub_halfReTr (u : NovSUtwo.El) :
    NovSUtwo.price u = 1 - halfReTr (suTwoEquivSU2Mat u) := by
  unfold YM.Gauge.price halfReTr
  change 1 - (NovSUtwo.mat u).trace.re / ((1 + 1 : ℕ) : ℝ) = 1 - (NovSUtwo.mat u).trace.re / 2
  norm_num

/-- `halfReTr` is invariant under group inversion (`halfReTr g⁻¹ = halfReTr g`). -/
theorem halfReTr_inv (g : SU2Mat) : halfReTr g⁻¹ = halfReTr g := by
  unfold halfReTr
  change (Matrix.trace (star g.val)).re / 2 = (Matrix.trace g.val).re / 2
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- Pushing November's normalized Haar measure `NovSUtwo.probHaar` forward along
`suTwoMeasurableEquivSU2Mat` yields MLX2's unique Haar probability measure `su2Haar`. -/
theorem map_probHaar_eq_su2Haar :
    Measure.map suTwoMeasurableEquivSU2Mat NovSUtwo.probHaar = su2Haar := by
  let μ : Measure SU2Mat := Measure.map suTwoMeasurableEquivSU2Mat NovSUtwo.probHaar
  haveI : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map suTwoMeasurableEquivSU2Mat.measurable.aemeasurable
  haveI : μ.IsMulLeftInvariant := by
    constructor
    intro g
    have hcomp :
        (fun x : SU2Mat => g * x) ∘ (suTwoMeasurableEquivSU2Mat : NovSUtwo.El → SU2Mat) =
          (suTwoMeasurableEquivSU2Mat : NovSUtwo.El → SU2Mat) ∘
            (fun u : NovSUtwo.El => suTwoEquivSU2Mat.symm g * u) := by
      funext u
      simp only [Function.comp_apply, suTwoMeasurableEquivSU2Mat_apply, map_mul,
        MulEquiv.apply_symm_apply]
    change Measure.map (fun x : SU2Mat => g * x)
        (Measure.map suTwoMeasurableEquivSU2Mat NovSUtwo.probHaar) =
      Measure.map suTwoMeasurableEquivSU2Mat NovSUtwo.probHaar
    rw [Measure.map_map (measurable_const_mul g) suTwoMeasurableEquivSU2Mat.measurable,
      hcomp, ← Measure.map_map suTwoMeasurableEquivSU2Mat.measurable
        (measurable_const_mul (suTwoEquivSU2Mat.symm g)),
      MeasureTheory.map_mul_left_eq_self NovSUtwo.probHaar (suTwoEquivSU2Mat.symm g)]
  exact su2Haar_unique μ

/-- `suTwoMeasurableEquivSU2Mat` is measure-preserving from `NovSUtwo.probHaar` to `su2Haar`. -/
theorem measurePreserving_suTwoEquivSU2Mat :
    MeasurePreserving suTwoMeasurableEquivSU2Mat NovSUtwo.probHaar su2Haar :=
  ⟨suTwoMeasurableEquivSU2Mat.measurable, map_probHaar_eq_su2Haar⟩

/-- Inverse Haar transport: `suTwoMeasurableEquivSU2Mat.symm` is measure-preserving
from `su2Haar` to `NovSUtwo.probHaar`. -/
theorem measurePreserving_suTwoEquivSU2Mat_symm :
    MeasurePreserving suTwoMeasurableEquivSU2Mat.symm su2Haar NovSUtwo.probHaar :=
  measurePreserving_suTwoEquivSU2Mat.symm suTwoMeasurableEquivSU2Mat

-- ============================================================================
-- Section 2: Isotropic 4D Torus & Configuration-Space Product-Haar Transport
-- ============================================================================

/-- Equivalence between November's periodic torus sites `Fin 4 → ZMod l.val` and
MLX2's `Fin 4 → Fin l.val`. -/
def siteEquiv (l : ℕ+) : YM.Lattice.Site l ≃ MathIR.YM.CanonicalSU2Wilson.Site l.val :=
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  Equiv.piCongrRight fun _ => (ZMod.finEquiv l.val).symm.toEquiv

/-- Equivalence between November's oriented torus links and MLX2's oriented torus links. -/
def linkEquiv (l : ℕ+) :
    YM.Lattice.Edge (YM.Lattice.Site l) ≃ MathIR.YM.CanonicalSU2Wilson.Link l.val :=
  Equiv.prodCongr (siteEquiv l) (Equiv.refl _)

/-- Equivalence between November's oriented plaquettes and MLX2's oriented plaquettes. -/
def plaqEquiv (l : ℕ+) :
    YM.Lattice.Face (YM.Lattice.Per l) ≃ MathIR.YM.CanonicalSU2Wilson.Plaq l.val :=
  Equiv.prodCongr (siteEquiv l) (Equiv.refl _)

private lemma val_finEquiv_symm {n : ℕ} [NeZero n] (z : ZMod n) :
    ((ZMod.finEquiv n).symm z).val = z.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m => rfl

/-- Site equivalence intertwines November's `+ step μ` with MLX2's `shiftSite`. -/
theorem siteEquiv_add_step (l : ℕ+) (hl : 3 ≤ l.val) (x : YM.Lattice.Site l) (μ : Fin 4) :
    siteEquiv l (x + YM.Lattice.step μ) =
      MathIR.YM.CanonicalSU2Wilson.shiftSite l.val hl (siteEquiv l x) μ := by
  haveI : NeZero l.val := ⟨l.ne_zero⟩
  funext ν
  by_cases h : ν = μ
  · subst h
    apply Fin.ext
    simp only [siteEquiv, Equiv.piCongrRight_apply, Pi.map_apply,
      MathIR.YM.CanonicalSU2Wilson.shiftSite, ↓reduceIte, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, val_finEquiv_symm]
    have hstep : (x + (YM.Lattice.step ν : YM.Lattice.Site l)) ν = x ν + 1 := by
      simp [YM.Lattice.step_apply]
    haveI : Fact (1 < l.val) := ⟨by omega⟩
    rw [hstep, ZMod.val_add, ZMod.val_one l.val]
  · simp only [siteEquiv, Equiv.piCongrRight_apply, Pi.map_apply,
      MathIR.YM.CanonicalSU2Wilson.shiftSite, h, ↓reduceIte]
    have hstep : (x + (YM.Lattice.step μ : YM.Lattice.Site l)) ν = x ν := by
      simp [YM.Lattice.step_apply, h]
    rw [hstep]

/-- Explicit measurable equivalence between November's 4D periodic `SU(2)` link configurations
and MLX2's canonical 4D periodic `SU(2)` link configurations. -/
def cfgEquiv (l : ℕ+) :
    YM.Wilson.Config NovSUtwo l ≃ᵐ MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val :=
  (MeasurableEquiv.piCongrRight fun _ => suTwoMeasurableEquivSU2Mat).trans
    (MeasurableEquiv.piCongrLeft (fun _ => SU2Mat) (linkEquiv l))

theorem cfgEquiv_apply (l : ℕ+) (U : YM.Wilson.Config NovSUtwo l)
    (e : MathIR.YM.CanonicalSU2Wilson.Link l.val) :
    cfgEquiv l U e = suTwoEquivSU2Mat (U ((linkEquiv l).symm e)) := by
  simp only [cfgEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  rfl

theorem cfgEquiv_apply_link (l : ℕ+) (U : YM.Wilson.Config NovSUtwo l)
    (e : YM.Lattice.Edge (YM.Lattice.Site l)) :
    cfgEquiv l U (linkEquiv l e) = suTwoEquivSU2Mat (U e) := by
  rw [cfgEquiv_apply, Equiv.symm_apply_apply]

/-- `cfgEquiv l` transports November's product Haar prior to MLX2's `prodHaar`. -/
theorem measurePreserving_cfgEquiv_prior (l : ℕ+) :
    MeasurePreserving (cfgEquiv l)
      (YM.Wilson.prior NovSUtwo l)
      (MathIR.YM.CanonicalSU2Wilson.prodHaar l.val) := by
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.piCongrRight fun _ : YM.Lattice.Edge (YM.Lattice.Site l) =>
          suTwoMeasurableEquivSU2Mat)
        (YM.Wilson.prior NovSUtwo l)
        (Measure.pi fun _ : YM.Lattice.Edge (YM.Lattice.Site l) => su2Haar) := by
    refine ⟨(MeasurableEquiv.piCongrRight fun _ => suTwoMeasurableEquivSU2Mat).measurable, ?_⟩
    unfold YM.Wilson.prior
    have hmap :=
      Measure.pi_map_pi
        (μ := fun _ : YM.Lattice.Edge (YM.Lattice.Site l) => NovSUtwo.probHaar)
        (f := fun _ : YM.Lattice.Edge (YM.Lattice.Site l) =>
          (suTwoMeasurableEquivSU2Mat : NovSUtwo.El → SU2Mat))
        (fun _ => suTwoMeasurableEquivSU2Mat.measurable.aemeasurable)
    have hfn :
        (⇑(MeasurableEquiv.piCongrRight fun _ : YM.Lattice.Edge (YM.Lattice.Site l) =>
          suTwoMeasurableEquivSU2Mat)) =
        (fun (x : YM.Wilson.Config NovSUtwo l) (i : YM.Lattice.Edge (YM.Lattice.Site l)) =>
          suTwoMeasurableEquivSU2Mat (x i)) := rfl
    rw [hfn]
    simpa only [map_probHaar_eq_su2Haar] using hmap
  have h2 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : MathIR.YM.CanonicalSU2Wilson.Link l.val => SU2Mat)
          (linkEquiv l))
        (Measure.pi fun _ : YM.Lattice.Edge (YM.Lattice.Site l) => su2Haar)
        (MathIR.YM.CanonicalSU2Wilson.prodHaar l.val) := by
    unfold MathIR.YM.CanonicalSU2Wilson.prodHaar
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : MathIR.YM.CanonicalSU2Wilson.Link l.val => su2Haar) (linkEquiv l)
  exact h2.comp h1

/-- Exact plaquette holonomy match across `cfgEquiv l` and `plaqEquiv l`. -/
theorem suTwoEquivSU2Mat_faceValue (l : ℕ+) (hl : 3 ≤ l.val)
    (U : YM.Wilson.Config NovSUtwo l) (p : YM.Lattice.Face (YM.Lattice.Per l)) :
    suTwoEquivSU2Mat (YM.Lattice.faceValue U p) =
      MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl (cfgEquiv l U) (plaqEquiv l p) := by
  rcases p with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  have hface :
      YM.Lattice.faceValue U (x, ⟨(i, j), hij⟩) =
        U (x, i) * (U (x + YM.Lattice.step i, j) *
          ((U (x + YM.Lattice.step j, i))⁻¹ * (U (x, j))⁻¹)) := by
    simp only [YM.Lattice.faceValue, YM.Lattice.square, YM.Lattice.travel,
      YM.Lattice.Step.pos_read, YM.Lattice.Step.neg_read,
      YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg, mul_one]
    congr 4 <;> abel_nf
  rw [hface]
  simp only [map_mul, map_inv]
  unfold MathIR.YM.CanonicalSU2Wilson.plaqHolonomy
    MathIR.YM.CanonicalSU2Wilson.plaqLink1
    MathIR.YM.CanonicalSU2Wilson.plaqLink2
    MathIR.YM.CanonicalSU2Wilson.plaqLink3
    MathIR.YM.CanonicalSU2Wilson.plaqLink4
  simp only [plaqEquiv, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  have h1 : cfgEquiv l U (siteEquiv l x, i) = suTwoEquivSU2Mat (U (x, i)) :=
    cfgEquiv_apply_link l U (x, i)
  have h2 :
      cfgEquiv l U (MathIR.YM.CanonicalSU2Wilson.shiftSite l.val hl (siteEquiv l x) i, j) =
        suTwoEquivSU2Mat (U (x + YM.Lattice.step i, j)) := by
    rw [← siteEquiv_add_step l hl x i]
    exact cfgEquiv_apply_link l U (x + YM.Lattice.step i, j)
  have h3 :
      cfgEquiv l U (MathIR.YM.CanonicalSU2Wilson.shiftSite l.val hl (siteEquiv l x) j, i) =
        suTwoEquivSU2Mat (U (x + YM.Lattice.step j, i)) := by
    rw [← siteEquiv_add_step l hl x j]
    exact cfgEquiv_apply_link l U (x + YM.Lattice.step j, i)
  have h4 : cfgEquiv l U (siteEquiv l x, j) = suTwoEquivSU2Mat (U (x, j)) :=
    cfgEquiv_apply_link l U (x, j)
  rw [h1, h2, h3, h4, mul_assoc, mul_assoc]

/-- Reversed-orientation plaquette trace invariance: reversing the traversal order
of a plaquette (such as a `(2, 0)` plane versus `(0, 2)`) leaves `halfReTr` unchanged. -/
theorem halfReTr_plaqHolonomy_rev (L : ℕ) (hL : 3 ≤ L)
    (U : MathIR.YM.CanonicalSU2Wilson.GaugeConfig L)
    (p : MathIR.YM.CanonicalSU2Wilson.Plaq L) :
    halfReTr (U (p.1, p.2.1.2) *
      U (MathIR.YM.CanonicalSU2Wilson.shiftSite L hL p.1 p.2.1.2, p.2.1.1) *
      (U (MathIR.YM.CanonicalSU2Wilson.shiftSite L hL p.1 p.2.1.1, p.2.1.2))⁻¹ *
      (U (p.1, p.2.1.1))⁻¹) =
      halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy L hL U p) := by
  have hinv :
      (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy L hL U p)⁻¹ =
        U (p.1, p.2.1.2) *
          U (MathIR.YM.CanonicalSU2Wilson.shiftSite L hL p.1 p.2.1.2, p.2.1.1) *
          (U (MathIR.YM.CanonicalSU2Wilson.shiftSite L hL p.1 p.2.1.1, p.2.1.2))⁻¹ *
          (U (p.1, p.2.1.1))⁻¹ := by
    unfold MathIR.YM.CanonicalSU2Wilson.plaqHolonomy
      MathIR.YM.CanonicalSU2Wilson.plaqLink1
      MathIR.YM.CanonicalSU2Wilson.plaqLink2
      MathIR.YM.CanonicalSU2Wilson.plaqLink3
      MathIR.YM.CanonicalSU2Wilson.plaqLink4
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [← hinv, halfReTr_inv]

/-- Exact plaquette count on the 4D periodic torus: `|Plaq L| = 6 * L⁴`. -/
theorem card_plaq_eq (L : ℕ) :
    Fintype.card (MathIR.YM.CanonicalSU2Wilson.Plaq L) = 6 * L ^ 4 := by
  have hdir : Fintype.card MathIR.YM.CanonicalSU2Wilson.PlaqDir = 6 := by decide
  rw [Fintype.card_prod, hdir]
  simp only [MathIR.YM.CanonicalSU2Wilson.Site, Fintype.card_fun, Fintype.card_fin]
  ring

-- ============================================================================
-- Section 3: Exact Normalized Finite Wilson Law Identity (`exp(-6 β L⁴)` Cancellation)
-- ============================================================================

/-- Pointwise Wilson action shift:
`-β * YM.Wilson.energy U = -(6 * β * L⁴) + wilsonAction L hl β (cfgEquiv l U)`. -/
theorem neg_beta_energy_eq (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (U : YM.Wilson.Config NovSUtwo l) :
    -β * YM.Wilson.energy (G := NovSUtwo) U =
      -(6 * β * (l.val : ℝ) ^ 4) +
        MathIR.YM.CanonicalSU2Wilson.wilsonAction l.val hl β (cfgEquiv l U) := by
  have hsum :
      YM.Wilson.energy (G := NovSUtwo) U =
        (6 * (l.val : ℝ) ^ 4) -
          ∑ q : MathIR.YM.CanonicalSU2Wilson.Plaq l.val,
            halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl (cfgEquiv l U) q) := by
    unfold YM.Wilson.energy
    have hpt :
        ∀ p : YM.Lattice.Face (YM.Lattice.Per l),
          NovSUtwo.price (YM.Lattice.faceValue U p) =
            1 - halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl
              (cfgEquiv l U) (plaqEquiv l p)) := by
      intro p
      rw [price_eq_one_sub_halfReTr, suTwoEquivSU2Mat_faceValue l hl U p]
    simp_rw [hpt]
    rw [Equiv.sum_comp (plaqEquiv l)
      (fun q : MathIR.YM.CanonicalSU2Wilson.Plaq l.val =>
        1 - halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl (cfgEquiv l U) q))]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_plaq_eq l.val]
    push_cast
    rfl
  rw [hsum]
  unfold MathIR.YM.CanonicalSU2Wilson.wilsonAction
  ring

/-- Pointwise unnormalized Boltzmann weight factorization with explicit `exp(-6 β L⁴)` factor. -/
theorem bare_eq_exp_mul_wilsonWeight (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (U : YM.Wilson.Config NovSUtwo l) :
    YM.Wilson.bare (G := NovSUtwo) β U =
      Real.exp (-(6 * β * (l.val : ℝ) ^ 4)) *
        MathIR.YM.CanonicalSU2Wilson.wilsonWeight l.val hl β (cfgEquiv l U) := by
  unfold YM.Wilson.bare MathIR.YM.CanonicalSU2Wilson.wilsonWeight
  rw [neg_beta_energy_eq l hl β U, Real.exp_add]

/-- Exact partition-function factorization:
`YM.Wilson.partition NovSUtwo l β = exp(-6 β L⁴) * wilsonZ l.val hl β`. -/
theorem partition_eq_exp_mul_wilsonZ (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    YM.Wilson.partition NovSUtwo l β =
      Real.exp (-(6 * β * (l.val : ℝ) ^ 4)) *
        MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β := by
  unfold YM.Wilson.partition MathIR.YM.CanonicalSU2Wilson.wilsonZ
  simp_rw [bare_eq_exp_mul_wilsonWeight l hl β]
  rw [integral_const_mul]
  congr 1
  exact (measurePreserving_cfgEquiv_prior l).integral_comp'
    (MathIR.YM.CanonicalSU2Wilson.wilsonWeight l.val hl β)

/-- Exact cancellation of `exp(-6 β L⁴)` in the normalized Boltzmann density. -/
theorem normalized_density_eq (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (U : YM.Wilson.Config NovSUtwo l) :
    YM.Wilson.bare (G := NovSUtwo) β U / YM.Wilson.partition NovSUtwo l β =
      MathIR.YM.CanonicalSU2Wilson.wilsonWeight l.val hl β (cfgEquiv l U) /
        MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β := by
  rw [bare_eq_exp_mul_wilsonWeight l hl β U, partition_eq_exp_mul_wilsonZ l hl β]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

/-- **Main Measure Identification (`YM.Wilson.law`):**
Pushing November's finite-volume 4D `SU(2)` Wilson law forward along `cfgEquiv l`
recovers MLX2's `canonicalWilsonMeasure l.val hl β` identically. -/
theorem wilsonLaw_map_cfgEquiv (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    Measure.map (cfgEquiv l) (YM.Wilson.law NovSUtwo l β) =
      MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β := by
  let f : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → ℝ≥0∞ :=
    fun W => ENNReal.ofReal
      (MathIR.YM.CanonicalSU2Wilson.wilsonWeight l.val hl β W /
        MathIR.YM.CanonicalSU2Wilson.wilsonZ l.val hl β)
  have hf : Measurable f :=
    (((MathIR.YM.CanonicalSU2Wilson.continuous_wilsonWeight l.val hl β).div_const _).measurable).ennreal_ofReal
  have hweight : ∀ U : YM.Wilson.Config NovSUtwo l,
      YM.Wilson.weight (G := NovSUtwo) β U = f (cfgEquiv l U) := by
    intro U
    unfold YM.Wilson.weight
    simp only [f, normalized_density_eq l hl β U]
  ext s hs
  rw [Measure.map_apply (cfgEquiv l).measurable hs]
  unfold YM.Wilson.law MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure
  rw [withDensity_apply _ ((cfgEquiv l).measurable hs), withDensity_apply _ hs]
  simp_rw [hweight]
  rw [← setLIntegral_map hs hf (cfgEquiv l).measurable,
    (measurePreserving_cfgEquiv_prior l).map_eq]

/-- `cfgEquiv l` is measure-preserving between the normalized finite Wilson laws. -/
theorem measurePreserving_cfgEquiv_wilsonLaw (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    MeasurePreserving (cfgEquiv l)
      (YM.Wilson.law NovSUtwo l β)
      (MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) :=
  ⟨(cfgEquiv l).measurable, wilsonLaw_map_cfgEquiv l hl β⟩

private theorem wilsonLaw_map_cast {G : YM.Gauge} (hG : G = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    Measure.map (fun U : YM.Wilson.Config G l => cfgEquiv l (hG ▸ U))
      (YM.Wilson.law G l β) =
      MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β := by
  subst hG
  exact wilsonLaw_map_cfgEquiv l hl β

/-- **Main Measure Identification (`YangMills.wilsonLaw`):**
For any `g : YangMills.GaugeGroup` whose underlying gauge group is `NovSUtwo`,
the public `YangMills.wilsonLaw g l β g.core.probHaar` pushes forward identically
to MLX2's `canonicalWilsonMeasure l.val hl β`. -/
theorem yangMills_wilsonLaw_map_cfgEquiv (g : YangMills.GaugeGroup)
    (hg : g.core = NovSUtwo) (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ) :
    Measure.map (fun U : YangMills.Configuration g l => cfgEquiv l (hg ▸ U))
      (YangMills.wilsonLaw g l β g.core.probHaar) =
      MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β := by
  rw [YangMills.law_eq l β]
  exact wilsonLaw_map_cast hg l hl β

-- ============================================================================
-- Section 4: Literal Finite-Moment Pullback
-- ============================================================================

/-- Exact Bochner-integral pullback for any observable `F` on MLX2's 4D configuration space. -/
theorem wilson_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (F : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → E) :
    ∫ U, F U ∂(MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) =
      ∫ V, F (cfgEquiv l V) ∂(YM.Wilson.law NovSUtwo l β) :=
  ((measurePreserving_cfgEquiv_wilsonLaw l hl β).integral_comp' F).symm

/-- Exact complex expectation pullback into November's `YM.Wilson.moment`. -/
theorem wilson_moment_eq (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (F : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → ℂ) :
    ∫ U, F U ∂(MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) =
      YM.Wilson.moment (G := NovSUtwo) (n := l) β (fun V => F (cfgEquiv l V)) :=
  wilson_integral_eq l hl β F

/-- Exact pullback for any finite product of complex observables (finite-moment cylinder). -/
theorem wilson_finiteProduct_moment_eq {k : ℕ} (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (f : Fin k → MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → ℂ) :
    ∫ U, (∏ i : Fin k, f i U) ∂(MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) =
      ∫ V, (∏ i : Fin k, f i (cfgEquiv l V)) ∂(YM.Wilson.law NovSUtwo l β) :=
  wilson_integral_eq l hl β (fun U => ∏ i : Fin k, f i U)

/-- Exact pullback for any finite product of plaquette half-trace observables:
MLX2 plaquette `halfReTr` products equal November `1 - price (faceValue ...)` products. -/
theorem wilson_plaquette_moment_eq {k : ℕ} (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (p : Fin k → MathIR.YM.CanonicalSU2Wilson.Plaq l.val) :
    ∫ U, (∏ i : Fin k, halfReTr (MathIR.YM.CanonicalSU2Wilson.plaqHolonomy l.val hl U (p i)))
        ∂(MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) =
      ∫ V, (∏ i : Fin k,
          (1 - NovSUtwo.price (YM.Lattice.faceValue V ((plaqEquiv l).symm (p i)))))
        ∂(YM.Wilson.law NovSUtwo l β) := by
  rw [wilson_integral_eq l hl β]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp := suTwoEquivSU2Mat_faceValue l hl V ((plaqEquiv l).symm (p i))
  rw [Equiv.apply_symm_apply] at hp
  rw [← hp, price_eq_one_sub_halfReTr]
  ring

private theorem wilson_integral_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : YM.Gauge} (hG : G = NovSUtwo) (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (F : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → E) :
    ∫ U, F U ∂(MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) =
      ∫ V, F (cfgEquiv l (hG ▸ V)) ∂(YM.Wilson.law G l β) := by
  subst hG
  exact wilson_integral_eq l hl β F

/-- Exact Bochner-integral pullback for the public `YangMills.wilsonLaw`. -/
theorem yangMills_wilsonLaw_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : YangMills.GaugeGroup) (hg : g.core = NovSUtwo)
    (l : ℕ+) (hl : 3 ≤ l.val) (β : ℝ)
    (F : MathIR.YM.CanonicalSU2Wilson.GaugeConfig l.val → E) :
    ∫ U, F U ∂(MathIR.YM.CanonicalSU2Wilson.canonicalWilsonMeasure l.val hl β) =
      ∫ V, F (cfgEquiv l (hg ▸ V)) ∂(YangMills.wilsonLaw g l β g.core.probHaar) := by
  rw [YangMills.law_eq l β]
  exact wilson_integral_cast hg l hl β F

end NovemberBridge

#print axioms NovemberBridge.suTwoEquivSU2Mat
#print axioms NovemberBridge.price_eq_one_sub_halfReTr
#print axioms NovemberBridge.halfReTr_inv
#print axioms NovemberBridge.map_probHaar_eq_su2Haar
#print axioms NovemberBridge.measurePreserving_suTwoEquivSU2Mat
#print axioms NovemberBridge.measurePreserving_suTwoEquivSU2Mat_symm
#print axioms NovemberBridge.measurePreserving_cfgEquiv_prior
#print axioms NovemberBridge.suTwoEquivSU2Mat_faceValue
#print axioms NovemberBridge.halfReTr_plaqHolonomy_rev
#print axioms NovemberBridge.neg_beta_energy_eq
#print axioms NovemberBridge.partition_eq_exp_mul_wilsonZ
#print axioms NovemberBridge.normalized_density_eq
#print axioms NovemberBridge.wilsonLaw_map_cfgEquiv
#print axioms NovemberBridge.yangMills_wilsonLaw_map_cfgEquiv
#print axioms NovemberBridge.wilson_integral_eq
#print axioms NovemberBridge.wilson_moment_eq
#print axioms NovemberBridge.wilson_finiteProduct_moment_eq
#print axioms NovemberBridge.wilson_plaquette_moment_eq
#print axioms NovemberBridge.yangMills_wilsonLaw_integral_eq
