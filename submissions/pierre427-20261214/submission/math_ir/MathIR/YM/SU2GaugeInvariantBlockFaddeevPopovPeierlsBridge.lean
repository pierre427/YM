/-
  SU2GaugeInvariantBlockFaddeevPopovPeierlsBridge.lean — Exact 32-Link Gauge-Invariant
  Faddeev–Popov Disintegration Identity & 3× Sharper Plaquette Peierls Bound on the
  4D `2⁴` `SU(2)` Wilson Block

  Target toolchain: Lean 4.32.0 + Mathlib (MathIR package).
  Scope: exploratory_research (NOT mlx2 runtime verification).

  Core analytical breakthrough (Category C/D constructive closure — Cycle 2):
    In `SU2ExactHaarBlockPeierlsCancellationBridge`, the `β`-independent nonlinear
    Peierls bound on the 4D `2⁴` `SU(2)` block was proved on the 17-link axial-gauge
    space `SU(2)^{17}` for the link-level large-field event
    `{ V | ∃ i, 1 - halfTr(V i) ≥ η }`, giving exponent `-β * η / 6`.

    This module eliminates the axial-gauge restriction completely and upgrades the
    observable to a 100% gauge-invariant plaquette large-field event on the full
    32-link product Haar measure `blockFullHaar32 := Measure.pi (fun _ : Link4 => physHaarSU2)`:

    1. **Explicit Spanning-Tree Axial-Gauge Fixing on `block2x2x2x2Lattice`:**
       Constructs `axialGaugeOfConfig : GaugeConfig block2x2x2x2Lattice → Site4 → SU2`
       explicitly by multiplying link variables along the unique rooted spanning-tree
       path of length `≤ 4` from `(0,0,0,0)` to each vertex `(x0, x1, x2, x3) : Site4`,
       proves `axialGaugeOfConfig_origin`, proves that every one of the 15 tree links
       is mapped to `1 : SU2` (`gaugeTransform_axialGaugeOfConfig_isAxialGauge`), proves
       that `axialGaugeOfConfig` depends only on the 15 tree links, and proves continuity
       and measurability.

    2. **Exact 32-Link → 17-Link Faddeev–Popov Disintegration Identity (Zero Jacobians!):**
       Splits `Link4` into the 15 spanning-tree links `TreeLink` and 17 free links `Fin 17`,
       decomposes `blockFullHaar32` via Fubini (`measurePreserving_piEquivPiSubtypeProd` and
       `measurePreserving_piCongrLeft`), and uses left- and right-invariance of `physHaarSU2`
       (`physHaarSU2_isMulLeftInvariant`, `physHaarSU2_isMulRightInvariant`) to show that for
       every fixed tree configuration `T`, the induced gauge transformation on the 17 free
       links is a measure-preserving bijection on `blockHaar17`. Consequently:
       - `faddeevPopov_block2x2x2x2_exact`: for every gauge-invariant `blockFullHaar32`-integrable
         observable `F : GaugeConfig block2x2x2x2Lattice → ℝ`,
           `∫ U, F U ∂blockFullHaar32 = ∫ V, F (axialConfigOfFin17 V) ∂blockHaar17`.
       - `faddeevPopov_block2x2x2x2_setIntegral`: the corresponding exact set-integral
         identity for every measurable gauge-invariant event `A`.

    3. **Exact 32-Link Partition Function Equality & Two-Sided `β^{-51/2}` Scaling Law:**
       Defines `fullBlockBoltzWeight32 β U := exp (-β * blockWilsonDefect U)` and
       `fullBlockPartitionZ32 β := ∫ U, fullBlockBoltzWeight32 β U ∂blockFullHaar32`, proves
       `fullBlockPartitionZ32_eq_axial : fullBlockPartitionZ32 β = blockPartitionZ β` for ALL
       `β : ℝ`, and transfers the exact two-sided `β^{-51/2}` scaling law for all `β ≥ 1/10`.

    4. **Unconditional `β`-Independent Gauge-Invariant Plaquette Peierls Bound (3× Sharper):**
       Defines the 100% gauge-invariant plaquette large-field event
       `blockPlaqLargeFieldEvent ε := { U | ∃ p : Plaq4, ε ≤ 1 - halfTr(U_p) }`, proves it
       is measurable and gauge-invariant, and proves:
       - `su2_32link_gauge_invariant_plaq_peierls_beta_independent`:
         For ALL `β ≥ 1 / 10` and ALL `ε > 0` (non-vacuous on `0 < ε < 2`),
           `fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε) ≤ blockPeierlsConst * exp (-β * ε / 2)`,
         improving the exponent by an exact factor of 3 over the Cycle 1 link-level bound
         (`-β * ε / 2` vs `-β * η / 6`) because `blockWilsonDefect U ≥ ε` directly on
         `blockPlaqLargeFieldEvent ε`.
       - `su2_32link_gauge_invariant_plaq_peierls_summable_all_scales`:
         At the 4D `SU(2)` running coupling `β_k = 4 / g_k²` (for all `0 < g₀² ≤ 40`, `ε > 0`),
         the exact 32-link gauge-invariant plaquette large-field probability is dominated by
         `blockPeierlsConst * exp (-(2 * ε) / g_k²)`, is `Summable` over all `k : ℕ` with an
         explicit closed-form geometric series bound, and tends to `0` as `k → ∞`.

  What this module does NOT establish:
    - This is a single-block (`2⁴`, 32 links, 24 plaquettes) free-boundary Faddeev–Popov
      and Peierls bound; it does NOT couple arbitrarily many `2⁴` blocks on a growing 4D
      torus `T_L^4` (`L → ∞`) or control inter-block boundary fluctuation determinants.
    - It does NOT link `fullBlockWilsonProb32` to the abstract RG remainder `rem k` or
      mass-gap error `ε k` in `PhysicalBlockSpinRGBridge`, nor does it discharge the
      small-field perturbative fluctuation remainder `C_pert * g_k⁴` or the IR mass-gap
      seed `m k₀ > 0`.
    - It does NOT establish a full constructive 4D continuum Yang–Mills theory or solve the
      Millennium Mass Gap problem.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.PhysicalSU2WilsonMeasure
import MathIR.YM.SU2SmallFieldQuadraticCoercivityBridge
import MathIR.YM.SU2NonlinearBlockCoercivityBridge
import MathIR.YM.SU2ExactHaarBlockPeierlsCancellationBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge

set_option linter.unusedVariables false

namespace MathIR.YM.SU2GaugeInvariantBlockFaddeevPopovPeierls

open MeasureTheory Filter Topology Real
open MathIR.YM.PhysicalSU2WilsonMeasure
open MathIR.YM.SU2SmallFieldQuadraticCoercivity
open MathIR.YM.SU2NonlinearBlockCoercivity
open MathIR.YM.SU2ExactHaarBlockPeierlsCancellation
open MathIR.YM.BalabanSmallLargeFieldRG

local instance : SecondCountableTopology SU2 :=
  Topology.IsInducing.secondCountableTopology (⟨rfl⟩ : Topology.IsInducing SU2.toProd)

-- ============================================================================
-- Section 1: Explicit Spanning-Tree Axial-Gauge Fixing on `block2x2x2x2Lattice`
-- ============================================================================

/-- Explicit spanning-tree gauge transformation `g : Site4 → SU2` that fixes all 15
    tree links of `block2x2x2x2Lattice` to `1 : SU2`. For each vertex `(x0, x1, x2, x3)`,
    `axialGaugeOfConfig U (x0, x1, x2, x3)` is the ordered product of link variables along
    the unique spanning-tree path of length `≤ 4` from `(0,0,0,0)` to `(x0, x1, x2, x3)`. -/
def axialGaugeOfConfig (U : GaugeConfig block2x2x2x2Lattice) (s : Site4) : SU2 :=
  let (x0, x1, x2, x3) := s
  (if x0 = f1 then U (d0, f0, f0, f0) else 1) *
  (if x1 = f1 then U (d1, x0, f0, f0) else 1) *
  (if x2 = f1 then U (d2, x0, x1, f0) else 1) *
  (if x3 = f1 then U (d3, x0, x1, x2) else 1)

/-- At the root vertex `(0,0,0,0)`, the spanning-tree gauge transformation is `1 : SU2`. -/
@[simp] theorem axialGaugeOfConfig_origin (U : GaugeConfig block2x2x2x2Lattice) :
    axialGaugeOfConfig U (f0, f0, f0, f0) = 1 := by
  simp [axialGaugeOfConfig, f0, f1]

/-- `axialGaugeOfConfig U` depends ONLY on the values of `U` on the 15 spanning-tree links. -/
theorem axialGaugeOfConfig_congr_tree {U₁ U₂ : GaugeConfig block2x2x2x2Lattice}
    (h : ∀ e : Link4, isTreeLink e = true → U₁ e = U₂ e) :
    axialGaugeOfConfig U₁ = axialGaugeOfConfig U₂ := by
  funext ⟨x0, x1, x2, x3⟩
  unfold axialGaugeOfConfig
  dsimp only
  have h0 : U₁ (d0, f0, f0, f0) = U₂ (d0, f0, f0, f0) := h _ (by rfl)
  have h1 : U₁ (d1, x0, f0, f0) = U₂ (d1, x0, f0, f0) := h _ (by rfl)
  have h2 : U₁ (d2, x0, x1, f0) = U₂ (d2, x0, x1, f0) := h _ (by rfl)
  have h3 : U₁ (d3, x0, x1, x2) = U₂ (d3, x0, x1, x2) := h _ (by rfl)
  simp only [h0, h1, h2, h3]

/-- **Exact Spanning-Tree Axial-Gauge Fixing Theorem:**
    Applying `axialGaugeOfConfig U` to ANY 32-link configuration `U` maps every one of
    the 15 spanning-tree links to `1 : SU2`. -/
theorem gaugeTransform_axialGaugeOfConfig_isAxialGauge
    (U : GaugeConfig block2x2x2x2Lattice) :
    IsAxialGaugeSU2 (gaugeTransform block2x2x2x2Lattice (axialGaugeOfConfig U) U) := by
  intro e he
  rcases e with ⟨d, a, b, c⟩
  fin_cases d
  · -- dir 0: tree link requires a = f0, b = f0, c = f0
    have htree : a = f0 ∧ b = f0 ∧ c = f0 := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        first | exact ⟨rfl, rfl, rfl⟩ | (exfalso; revert he; decide)
    rcases htree with ⟨rfl, rfl, rfl⟩
    simp [gaugeTransform, block2x2x2x2Lattice, linkSrc, linkDst, axialGaugeOfConfig,
      d0, f0, f1]
  · -- dir 1: tree link requires b = f0, c = f0
    have htree : b = f0 ∧ c = f0 := by
      fin_cases b <;> fin_cases c <;>
        first | exact ⟨rfl, rfl⟩ | (exfalso; fin_cases a <;> revert he <;> decide)
    rcases htree with ⟨rfl, rfl⟩
    simp [gaugeTransform, block2x2x2x2Lattice, linkSrc, linkDst, axialGaugeOfConfig,
      d1, f0, f1]
  · -- dir 2: tree link requires c = f0
    have htree : c = f0 := by
      fin_cases c <;> first | rfl | (exfalso; fin_cases a <;> fin_cases b <;> revert he <;> decide)
    subst htree
    simp [gaugeTransform, block2x2x2x2Lattice, linkSrc, linkDst, axialGaugeOfConfig,
      d2, f0, f1, mul_assoc]
  · -- dir 3: all 8 links are tree links
    simp [gaugeTransform, block2x2x2x2Lattice, linkSrc, linkDst, axialGaugeOfConfig,
      d3, f0, f1, mul_assoc]

/-- Continuity of `U ↦ axialGaugeOfConfig U s` for every site `s : Site4`. -/
lemma continuous_axialGaugeOfConfig_eval (s : Site4) :
    Continuous (fun U : GaugeConfig block2x2x2x2Lattice => axialGaugeOfConfig U s) := by
  rcases s with ⟨x0, x1, x2, x3⟩
  unfold axialGaugeOfConfig
  have h0 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice =>
      if x0 = f1 then U (d0, f0, f0, f0) else (1 : SU2)) := by
    by_cases hx : x0 = f1 <;> simp [hx]
    · exact continuous_apply _
    · exact continuous_const
  have h1 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice =>
      if x1 = f1 then U (d1, x0, f0, f0) else (1 : SU2)) := by
    by_cases hx : x1 = f1 <;> simp [hx]
    · exact continuous_apply _
    · exact continuous_const
  have h2 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice =>
      if x2 = f1 then U (d2, x0, x1, f0) else (1 : SU2)) := by
    by_cases hx : x2 = f1 <;> simp [hx]
    · exact continuous_apply _
    · exact continuous_const
  have h3 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice =>
      if x3 = f1 then U (d3, x0, x1, x2) else (1 : SU2)) := by
    by_cases hx : x3 = f1 <;> simp [hx]
    · exact continuous_apply _
    · exact continuous_const
  have h01 := SU2.continuous_mul_su2.comp (h0.prodMk h1)
  have h012 := SU2.continuous_mul_su2.comp (h01.prodMk h2)
  exact SU2.continuous_mul_su2.comp (h012.prodMk h3)

/-- Continuity of `axialGaugeOfConfig : GaugeConfig block2x2x2x2Lattice → Site4 → SU2`. -/
theorem continuous_axialGaugeOfConfig :
    Continuous axialGaugeOfConfig :=
  continuous_pi continuous_axialGaugeOfConfig_eval

/-- Measurability of `axialGaugeOfConfig : GaugeConfig block2x2x2x2Lattice → Site4 → SU2`. -/
theorem measurable_axialGaugeOfConfig :
    Measurable axialGaugeOfConfig :=
  measurable_pi_iff.mpr fun s => (continuous_axialGaugeOfConfig_eval s).measurable

-- ============================================================================
-- Section 2: Exact 32-Link → 17-Link Faddeev–Popov Disintegration Identity
-- ============================================================================

/-- The 15 spanning-tree links of `block2x2x2x2Lattice`. -/
abbrev TreeLink : Type := { e : Link4 // isTreeLink e = true }

/-- The 17 non-tree (free) links of `block2x2x2x2Lattice`. -/
abbrev NonTreeLink : Type := { e : Link4 // ¬ isTreeLink e = true }

/-- Canonical 32-link product Haar probability measure on `GaugeConfig block2x2x2x2Lattice`. -/
noncomputable def blockFullHaar32 : Measure (GaugeConfig block2x2x2x2Lattice) :=
  Measure.pi (fun _ : Link4 => physHaarSU2)

instance : IsProbabilityMeasure blockFullHaar32 := by
  unfold blockFullHaar32
  infer_instance

/-- Canonical 15-link product Haar probability measure on the spanning-tree links. -/
noncomputable def blockTreeHaar15 : Measure (TreeLink → SU2) :=
  Measure.pi (fun _ : TreeLink => physHaarSU2)

instance : IsProbabilityMeasure blockTreeHaar15 := by
  unfold blockTreeHaar15
  infer_instance

/-- Canonical 17-link product Haar probability measure on `NonTreeLink → SU2`. -/
noncomputable def blockNonTreeHaar17 : Measure (NonTreeLink → SU2) :=
  Measure.pi (fun _ : NonTreeLink => physHaarSU2)

instance : IsProbabilityMeasure blockNonTreeHaar17 := by
  unfold blockNonTreeHaar17
  infer_instance

lemma freeLinkOfFin17_not_tree (i : Fin 17) : ¬ isTreeLink (freeLinkOfFin17 i) = true := by
  fin_cases i <;> decide

/-- Explicit bijection `NonTreeLink ≃ Fin 17`. -/
def nonTreeLinkEquivFin17 : NonTreeLink ≃ Fin 17 where
  toFun e :=
    match h : fin17OfLink e.1 with
    | some i => i
    | none => absurd ((isTreeLink_iff_fin17OfLink_none e.1).mpr h) e.2
  invFun i := ⟨freeLinkOfFin17 i, freeLinkOfFin17_not_tree i⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    dsimp only
    split
    · rename_i i h
      apply Subtype.ext
      exact freeLinkOfFin17_of_some h
    · rename_i h
      exact absurd ((isTreeLink_iff_fin17OfLink_none e).mpr h) he
  right_inv i := by
    dsimp only
    split
    · rename_i j hj
      have h' := fin17OfLink_freeLinkOfFin17 i
      rw [hj] at h'
      exact Option.some.inj h'
    · rename_i hnone
      have h' := fin17OfLink_freeLinkOfFin17 i
      rw [hnone] at h'
      exact nomatch h'

/-- Measurable equivalence splitting a 32-link configuration `Link4 → SU2` into its
    15 tree links (`TreeLink → SU2`) and 17 free links (`Fin 17 → SU2`). -/
def configSplitMeasEquiv :
    GaugeConfig block2x2x2x2Lattice ≃ᵐ (TreeLink → SU2) × (Fin 17 → SU2) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4 => SU2)
      (fun e : Link4 => isTreeLink e = true)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (TreeLink → SU2))
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 17 => SU2) nonTreeLinkEquivFin17))

/-- `configSplitMeasEquiv` pushes `blockFullHaar32` forward to `blockTreeHaar15.prod blockHaar17`. -/
theorem measurePreserving_configSplitMeasEquiv :
    MeasurePreserving configSplitMeasEquiv blockFullHaar32
      (blockTreeHaar15.prod blockHaar17) := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4 => SU2)
        (fun e : Link4 => isTreeLink e = true))
      blockFullHaar32 (blockTreeHaar15.prod blockNonTreeHaar17) :=
    MeasureTheory.measurePreserving_piEquivPiSubtypeProd
      (fun _ : Link4 => physHaarSU2) (fun e : Link4 => isTreeLink e = true)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 17 => SU2) nonTreeLinkEquivFin17)
      blockNonTreeHaar17 blockHaar17 := by
    simpa [blockNonTreeHaar17, blockHaar17] using
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin 17 => physHaarSU2) nonTreeLinkEquivFin17)
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (TreeLink → SU2))
        (MeasurableEquiv.piCongrLeft (fun _ : Fin 17 => SU2) nonTreeLinkEquivFin17))
      (blockTreeHaar15.prod blockNonTreeHaar17)
      (blockTreeHaar15.prod blockHaar17) :=
    (MeasurePreserving.id blockTreeHaar15).prod h2
  exact h3.comp h1

/-- Recombine a 15-link tree configuration `T` and a 17-link free configuration `V`
    into a full 32-link configuration on `block2x2x2x2Lattice`. -/
def combineTreeFree (T : TreeLink → SU2) (V : Fin 17 → SU2) :
    GaugeConfig block2x2x2x2Lattice :=
  configSplitMeasEquiv.symm (T, V)

lemma combineTreeFree_tree (T : TreeLink → SU2) (V : Fin 17 → SU2)
    (e : Link4) (he : isTreeLink e = true) :
    combineTreeFree T V e = T ⟨e, he⟩ := by
  have h := congrFun (congrArg Prod.fst (configSplitMeasEquiv.apply_symm_apply (T, V))) ⟨e, he⟩
  exact h

lemma combineTreeFree_free (T : TreeLink → SU2) (V : Fin 17 → SU2) (i : Fin 17) :
    combineTreeFree T V (freeLinkOfFin17 i) = V i := by
  have h := congrFun (congrArg Prod.snd (configSplitMeasEquiv.apply_symm_apply (T, V))) i
  have hlhs : (configSplitMeasEquiv (combineTreeFree T V)).2 i =
      combineTreeFree T V (freeLinkOfFin17 i) := by
    change (Equiv.piCongrLeft (fun _ : Fin 17 => SU2) nonTreeLinkEquivFin17
      (fun e : NonTreeLink => combineTreeFree T V e.1)) i = _
    rw [show i = nonTreeLinkEquivFin17 ⟨freeLinkOfFin17 i, freeLinkOfFin17_not_tree i⟩ from
      (nonTreeLinkEquivFin17.apply_symm_apply i).symm]
    rw [Equiv.piCongrLeft_apply_apply]
    exact congrArg (combineTreeFree T V ∘ freeLinkOfFin17)
      (nonTreeLinkEquivFin17.apply_symm_apply i).symm
  rw [← hlhs]
  exact h

/-- Gauge transformation `g(T) : Site4 → SU2` determined purely by the 15 tree links `T`. -/
def treeGauge (T : TreeLink → SU2) : GaugeTransform block2x2x2x2Lattice :=
  axialGaugeOfConfig (combineTreeFree T (fun _ => 1))

lemma treeGauge_eq_axialGaugeOfConfig (T : TreeLink → SU2) (V : Fin 17 → SU2) :
    treeGauge T = axialGaugeOfConfig (combineTreeFree T V) := by
  apply axialGaugeOfConfig_congr_tree
  intro e he
  rw [combineTreeFree_tree T (fun _ => 1) e he, combineTreeFree_tree T V e he]

/-- Single-link two-sided translation `u ↦ a * u * b⁻¹` as a measurable equivalence on `SU2`. -/
def su2BiTranslate (a b : SU2) : SU2 ≃ᵐ SU2 where
  toFun u := a * u * b⁻¹
  invFun u := a⁻¹ * u * b
  left_inv u := by simp [mul_assoc]
  right_inv u := by simp [mul_assoc]
  measurable_toFun :=
    SU2.measurable_mul_su2 (SU2.measurable_mul_su2 measurable_const measurable_id) measurable_const
  measurable_invFun :=
    SU2.measurable_mul_su2 (SU2.measurable_mul_su2 measurable_const measurable_id) measurable_const

/-- `su2BiTranslate a b` preserves `physHaarSU2` by left- and right-invariance of `physHaarSU2`. -/
theorem measurePreserving_su2BiTranslate (a b : SU2) :
    MeasurePreserving (su2BiTranslate a b) physHaarSU2 physHaarSU2 := by
  haveI : physHaarSU2.IsMulLeftInvariant := physHaarSU2_isMulLeftInvariant
  haveI : physHaarSU2.IsMulRightInvariant := physHaarSU2_isMulRightInvariant
  have hL : MeasurePreserving (fun u : SU2 => a * u) physHaarSU2 physHaarSU2 := by
    refine ⟨SU2.measurable_mul_su2 measurable_const measurable_id, ?_⟩
    exact MeasureTheory.map_mul_left_eq_self physHaarSU2 a
  have hR : MeasurePreserving (fun u : SU2 => u * b⁻¹) physHaarSU2 physHaarSU2 := by
    refine ⟨SU2.measurable_mul_su2 measurable_id measurable_const, ?_⟩
    exact MeasureTheory.map_mul_right_eq_self physHaarSU2 b⁻¹
  exact hR.comp hL

/-- Induced bi-translation on `Fin 17 → SU2` by a fixed tree gauge `treeGauge T`. -/
def freeLinksGaugeEquiv (T : TreeLink → SU2) : (Fin 17 → SU2) ≃ᵐ (Fin 17 → SU2) :=
  MeasurableEquiv.piCongrRight fun i : Fin 17 =>
    su2BiTranslate (treeGauge T (linkSrc (freeLinkOfFin17 i)))
      (treeGauge T (linkDst (freeLinkOfFin17 i)))

/-- For every fixed tree configuration `T`, `freeLinksGaugeEquiv T` preserves `blockHaar17`. -/
theorem measurePreserving_freeLinksGaugeEquiv (T : TreeLink → SU2) :
    MeasurePreserving (freeLinksGaugeEquiv T) blockHaar17 blockHaar17 := by
  unfold freeLinksGaugeEquiv blockHaar17
  have hcomp : ∀ i : Fin 17,
      MeasurePreserving
        (su2BiTranslate (treeGauge T (linkSrc (freeLinkOfFin17 i)))
          (treeGauge T (linkDst (freeLinkOfFin17 i))))
        physHaarSU2 physHaarSU2 :=
    fun i => measurePreserving_su2BiTranslate _ _
  exact MeasureTheory.measurePreserving_pi (fun _ : Fin 17 => physHaarSU2)
    (fun _ : Fin 17 => physHaarSU2) hcomp

/-- **Key Algebraic Identity:** Applying `treeGauge T` to `combineTreeFree T V` lands
    EXACTLY on `axialConfigOfFin17 (freeLinksGaugeEquiv T V)`. -/
theorem gaugeTransform_treeGauge_combineTreeFree (T : TreeLink → SU2) (V : Fin 17 → SU2) :
    gaugeTransform block2x2x2x2Lattice (treeGauge T) (combineTreeFree T V) =
      axialConfigOfFin17 (freeLinksGaugeEquiv T V) := by
  funext e
  by_cases htree : isTreeLink e = true
  · have hax : IsAxialGaugeSU2
        (gaugeTransform block2x2x2x2Lattice (treeGauge T) (combineTreeFree T V)) := by
      rw [treeGauge_eq_axialGaugeOfConfig T V]
      exact gaugeTransform_axialGaugeOfConfig_isAxialGauge (combineTreeFree T V)
    rw [hax e htree, axialConfigOfFin17_isAxialGauge (freeLinksGaugeEquiv T V) e htree]
  · cases hfin : fin17OfLink e with
    | none =>
      exact absurd ((isTreeLink_iff_fin17OfLink_none e).mpr hfin) htree
    | some i =>
      have he : freeLinkOfFin17 i = e := freeLinkOfFin17_of_some hfin
      subst he
      rw [axialConfigOfFin17_free]
      simp only [gaugeTransform, block2x2x2x2Lattice, combineTreeFree_free]
      rfl

/-- Gauge invariance predicate on real-valued observables on `block2x2x2x2Lattice`. -/
def IsGaugeInvariantObs (F : GaugeConfig block2x2x2x2Lattice → ℝ) : Prop :=
  ∀ (g : GaugeTransform block2x2x2x2Lattice) (U : GaugeConfig block2x2x2x2Lattice),
    F (gaugeTransform block2x2x2x2Lattice g U) = F U

/-- Gauge invariance predicate on events (subsets of `GaugeConfig block2x2x2x2Lattice`). -/
def IsGaugeInvariantSet (A : Set (GaugeConfig block2x2x2x2Lattice)) : Prop :=
  ∀ (g : GaugeTransform block2x2x2x2Lattice) (U : GaugeConfig block2x2x2x2Lattice),
    gaugeTransform block2x2x2x2Lattice g U ∈ A ↔ U ∈ A

/-- **HEADLINE BREAKTHROUGH THEOREM (`faddeevPopov_block2x2x2x2_exact`):**
    **Exact 32-Link → 17-Link Faddeev–Popov Disintegration Identity on `block2x2x2x2Lattice`.**
    For EVERY gauge-invariant `blockFullHaar32`-integrable function
    `F : GaugeConfig block2x2x2x2Lattice → ℝ`,
      `∫ U, F U ∂blockFullHaar32 = ∫ V, F (axialConfigOfFin17 V) ∂blockHaar17`.
    Proved purely from Fubini and bi-invariance of `physHaarSU2` (zero Jacobians!). -/
theorem faddeevPopov_block2x2x2x2_exact
    {F : GaugeConfig block2x2x2x2Lattice → ℝ}
    (hinv : IsGaugeInvariantObs F)
    (hint : Integrable F blockFullHaar32) :
    ∫ U, F U ∂blockFullHaar32 = ∫ V, F (axialConfigOfFin17 V) ∂blockHaar17 := by
  have hmp_symm : MeasurePreserving configSplitMeasEquiv.symm
      (blockTreeHaar15.prod blockHaar17) blockFullHaar32 :=
    measurePreserving_configSplitMeasEquiv.symm
  have hsplit :
      ∫ U, F U ∂blockFullHaar32 =
        ∫ p : (TreeLink → SU2) × (Fin 17 → SU2),
          F (combineTreeFree p.1 p.2) ∂(blockTreeHaar15.prod blockHaar17) := by
    have hcomp := hmp_symm.integral_comp' (g := F)
    simpa [combineTreeFree] using hcomp.symm
  have hint_prod :
      Integrable (fun p : (TreeLink → SU2) × (Fin 17 → SU2) => F (combineTreeFree p.1 p.2))
        (blockTreeHaar15.prod blockHaar17) := by
    exact (hmp_symm.integrable_comp_emb configSplitMeasEquiv.symm.measurableEmbedding).mpr hint
  rw [hsplit, MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ T : TreeLink → SU2,
      (∫ V : Fin 17 → SU2, F (combineTreeFree T V) ∂blockHaar17) =
        ∫ V : Fin 17 → SU2, F (axialConfigOfFin17 V) ∂blockHaar17 := by
    intro T
    have hrewrite :
        (fun V : Fin 17 → SU2 => F (combineTreeFree T V)) =
          fun V : Fin 17 → SU2 => F (axialConfigOfFin17 (freeLinksGaugeEquiv T V)) := by
      funext V
      rw [← hinv (treeGauge T) (combineTreeFree T V),
        gaugeTransform_treeGauge_combineTreeFree T V]
    rw [hrewrite]
    exact (measurePreserving_freeLinksGaugeEquiv T).integral_comp'
      (g := fun V => F (axialConfigOfFin17 V))
  simp_rw [hinner]
  rw [MeasureTheory.integral_const, probReal_univ, one_smul]

/-- **Exact 32-Link → 17-Link Faddeev–Popov Set-Integral Identity:**
    For every measurable gauge-invariant event `A` and every gauge-invariant
    `blockFullHaar32`-integrable function `F`,
      `∫ U in A, F U ∂blockFullHaar32 = ∫ V in axialConfigOfFin17 ⁻¹' A, F (axialConfigOfFin17 V) ∂blockHaar17`. -/
theorem faddeevPopov_block2x2x2x2_setIntegral
    {A : Set (GaugeConfig block2x2x2x2Lattice)}
    (hA_meas : MeasurableSet A)
    (hA_inv : IsGaugeInvariantSet A)
    {F : GaugeConfig block2x2x2x2Lattice → ℝ}
    (hF_inv : IsGaugeInvariantObs F)
    (hF_int : Integrable F blockFullHaar32) :
    ∫ U in A, F U ∂blockFullHaar32 =
      ∫ V in axialConfigOfFin17 ⁻¹' A, F (axialConfigOfFin17 V) ∂blockHaar17 := by
  have hind_inv : IsGaugeInvariantObs (A.indicator F) := by
    intro g U
    by_cases hU : U ∈ A
    · have hgU : gaugeTransform block2x2x2x2Lattice g U ∈ A := (hA_inv g U).mpr hU
      simp [Set.indicator_of_mem, hU, hgU, hF_inv g U]
    · have hgU : gaugeTransform block2x2x2x2Lattice g U ∉ A := by
        intro h
        exact hU ((hA_inv g U).mp h)
      simp [Set.indicator_of_notMem, hU, hgU]
  have hind_int : Integrable (A.indicator F) blockFullHaar32 :=
    hF_int.indicator hA_meas
  have hax_meas : Measurable axialConfigOfFin17 :=
    measurable_pi_iff.mpr fun e => (continuous_axialConfigOfFin17_eval e).measurable
  have hpre_meas : MeasurableSet (axialConfigOfFin17 ⁻¹' A) := hA_meas.preimage hax_meas
  rw [← MeasureTheory.integral_indicator hA_meas,
    faddeevPopov_block2x2x2x2_exact hind_inv hind_int,
    ← MeasureTheory.integral_indicator hpre_meas]
  congr 1

-- ============================================================================
-- Section 3: Exact 32-Link Partition Function Equality & `β^{-51/2}` Scaling Law
-- ============================================================================

/-- Unnormalized 32-link Wilson Boltzmann weight on `block2x2x2x2Lattice`. -/
noncomputable def fullBlockBoltzWeight32 (β : ℝ) (U : GaugeConfig block2x2x2x2Lattice) : ℝ :=
  Real.exp (-β * blockWilsonDefect U)

/-- Exact 32-link gauge-invariant Haar partition function on `block2x2x2x2Lattice`. -/
noncomputable def fullBlockPartitionZ32 (β : ℝ) : ℝ :=
  ∫ U, fullBlockBoltzWeight32 β U ∂blockFullHaar32

lemma blockWilsonDefect_gauge_invariant
    (g : GaugeTransform block2x2x2x2Lattice) (U : GaugeConfig block2x2x2x2Lattice) :
    blockWilsonDefect (gaugeTransform block2x2x2x2Lattice g U) = blockWilsonDefect U := by
  unfold blockWilsonDefect
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [halfTr_plaqHolonomy_gauge_invariant]

lemma fullBlockBoltzWeight32_gauge_invariant (β : ℝ) :
    IsGaugeInvariantObs (fullBlockBoltzWeight32 β) := by
  intro g U
  unfold fullBlockBoltzWeight32
  rw [blockWilsonDefect_gauge_invariant]

lemma continuous_plaqHolonomy_block (p : Plaq4) :
    Continuous (fun U : GaugeConfig block2x2x2x2Lattice =>
      plaqHolonomy block2x2x2x2Lattice U p) := by
  unfold plaqHolonomy
  have h1 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice => U (block2x2x2x2Lattice.e1 p)) :=
    continuous_apply _
  have h2 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice => U (block2x2x2x2Lattice.e2 p)) :=
    continuous_apply _
  have h3 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice => (U (block2x2x2x2Lattice.e3 p))⁻¹) :=
    SU2.continuous_inv_su2.comp (continuous_apply _)
  have h4 : Continuous (fun U : GaugeConfig block2x2x2x2Lattice => (U (block2x2x2x2Lattice.e4 p))⁻¹) :=
    SU2.continuous_inv_su2.comp (continuous_apply _)
  have h12 := SU2.continuous_mul_su2.comp (h1.prodMk h2)
  have h123 := SU2.continuous_mul_su2.comp (h12.prodMk h3)
  exact SU2.continuous_mul_su2.comp (h123.prodMk h4)

lemma continuous_blockWilsonDefect :
    Continuous (fun U : GaugeConfig block2x2x2x2Lattice => blockWilsonDefect U) := by
  unfold blockWilsonDefect
  refine continuous_finsetSum Finset.univ fun p _ => ?_
  exact continuous_const.sub (SU2.continuous_halfTr.comp (continuous_plaqHolonomy_block p))

lemma continuous_fullBlockBoltzWeight32 (β : ℝ) :
    Continuous (fullBlockBoltzWeight32 β) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_blockWilsonDefect)

lemma blockWilsonDefect_le_48 (U : GaugeConfig block2x2x2x2Lattice) :
    blockWilsonDefect U ≤ 48 := by
  unfold blockWilsonDefect
  have hle : ∀ p : Plaq4, 1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice U p) ≤ 2 := by
    intro p
    have habs := SU2.abs_halfTr_le_one (plaqHolonomy block2x2x2x2Lattice U p)
    linarith [(abs_le.mp habs).1]
  calc ∑ p : Plaq4, (1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice U p))
      ≤ ∑ _p : Plaq4, (2 : ℝ) := Finset.sum_le_sum fun p _ => hle p
    _ = (Fintype.card Plaq4 : ℝ) * 2 := by simp
    _ = 48 := by
      have hcard : Fintype.card Plaq4 = 24 := block2x2x2x2_counts.2.2.2.2.1
      rw [hcard]
      norm_num

lemma integrable_fullBlockBoltzWeight32 (β : ℝ) :
    Integrable (fullBlockBoltzWeight32 β) blockFullHaar32 := by
  refine Integrable.of_bound (continuous_fullBlockBoltzWeight32 β).aestronglyMeasurable
    (Real.exp (|β| * 48)) ?_
  filter_upwards with U
  unfold fullBlockBoltzWeight32
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ blockWilsonDefect U := blockWilsonDefect_nonneg U
  have h48 : blockWilsonDefect U ≤ 48 := blockWilsonDefect_le_48 U
  have hneg : -β ≤ |β| := neg_le_abs β
  calc -β * blockWilsonDefect U
      ≤ |β| * blockWilsonDefect U := mul_le_mul_of_nonneg_right hneg hnn
    _ ≤ |β| * 48 := mul_le_mul_of_nonneg_left h48 (abs_nonneg β)

/-- **HEADLINE EXACT IDENTITY (`fullBlockPartitionZ32_eq_axial`):**
    For ALL `β : ℝ`, the full 32-link gauge-invariant `2⁴` `SU(2)` Wilson partition function
    equals the 17-link axial-gauge partition function `blockPartitionZ β` identically. -/
theorem fullBlockPartitionZ32_eq_axial (β : ℝ) :
    fullBlockPartitionZ32 β = blockPartitionZ β := by
  unfold fullBlockPartitionZ32 blockPartitionZ
  exact faddeevPopov_block2x2x2x2_exact
    (fullBlockBoltzWeight32_gauge_invariant β)
    (integrable_fullBlockBoltzWeight32 β)

/-- **Exact Two-Sided `β^{-51/2}` Scaling Law for the Full 32-Link Partition Function:**
    For ALL `β ≥ 1 / 10`, `fullBlockPartitionZ32 β` satisfies the exact two-sided
    `β^{-51/2}` scaling envelope. -/
theorem fullBlockPartitionZ32_two_sided_scaling {β : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) :
    0 < fullBlockPartitionZ32 β ∧
      ((4 / (3 * Real.pi * Real.exp 1)) / ((10 * β) * Real.sqrt (10 * β))) ^ 17 ≤
        fullBlockPartitionZ32 β ∧
      fullBlockPartitionZ32 β ≤
        ((2 * Real.sqrt 2 / Real.pi) / ((β / 8) * Real.sqrt (β / 8))) ^ 17 := by
  rw [fullBlockPartitionZ32_eq_axial]
  exact blockPartitionZ_two_sided_scaling hβ

-- ============================================================================
-- Section 4: Unconditional `β`-Independent Gauge-Invariant Plaquette Peierls Bound
--            (3× Sharper Exponent `-β * ε / 2`!)
-- ============================================================================

/-- **100% Gauge-Invariant Plaquette Large-Field Event on `block2x2x2x2Lattice`:**
    At least one of the 24 plaquettes has Wilson defect `1 - halfTr(U_p) ≥ ε`. -/
def blockPlaqLargeFieldEvent (ε : ℝ) : Set (GaugeConfig block2x2x2x2Lattice) :=
  { U : GaugeConfig block2x2x2x2Lattice |
      ∃ p : Plaq4, ε ≤ 1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice U p) }

/-- `blockPlaqLargeFieldEvent ε` is Borel measurable for every `ε : ℝ`. -/
theorem measurableSet_blockPlaqLargeFieldEvent (ε : ℝ) :
    MeasurableSet (blockPlaqLargeFieldEvent ε) := by
  have heq : blockPlaqLargeFieldEvent ε =
      ⋃ p : Plaq4,
        { U : GaugeConfig block2x2x2x2Lattice |
            ε ≤ 1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice U p) } := by
    ext U
    simp [blockPlaqLargeFieldEvent]
  rw [heq]
  refine MeasurableSet.iUnion fun p => ?_
  have hcont : Continuous (fun U : GaugeConfig block2x2x2x2Lattice =>
      1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice U p)) :=
    continuous_const.sub (SU2.continuous_halfTr.comp (continuous_plaqHolonomy_block p))
  exact (isClosed_le continuous_const hcont).measurableSet

/-- `blockPlaqLargeFieldEvent ε` is 100% invariant under all local `SU(2)` gauge transformations. -/
theorem isGaugeInvariantSet_blockPlaqLargeFieldEvent (ε : ℝ) :
    IsGaugeInvariantSet (blockPlaqLargeFieldEvent ε) := by
  intro g U
  simp only [blockPlaqLargeFieldEvent, Set.mem_setOf_eq, halfTr_plaqHolonomy_gauge_invariant]

/-- Exact normalized 32-link gauge-invariant `2⁴` `SU(2)` Wilson block probability. -/
noncomputable def fullBlockWilsonProb32 (β : ℝ)
    (A : Set (GaugeConfig block2x2x2x2Lattice)) : ℝ :=
  (∫ U in A, fullBlockBoltzWeight32 β U ∂blockFullHaar32) / fullBlockPartitionZ32 β

lemma fullBlockWilsonProb32_nonneg {β : ℝ} (hβ : (1 : ℝ) / 10 ≤ β)
    (A : Set (GaugeConfig block2x2x2x2Lattice)) :
    0 ≤ fullBlockWilsonProb32 β A := by
  unfold fullBlockWilsonProb32
  apply div_nonneg
  · exact setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le)
  · exact (fullBlockPartitionZ32_two_sided_scaling hβ).1.le

/-- **HEADLINE BREAKTHROUGH THEOREM (`su2_32link_gauge_invariant_plaq_peierls_beta_independent`):**
    **Unconditional, `β`-Independent, 100% Gauge-Invariant 32-Link Plaquette Peierls Bound
    (3× Sharper Exponent `-β * ε / 2`).**
    For ALL `β ≥ 1 / 10` and ALL `ε > 0` (non-vacuous range `0 < ε < 2`),
      `fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε) ≤ blockPeierlsConst * exp (-β * ε / 2)`. -/
theorem su2_32link_gauge_invariant_plaq_peierls_beta_independent
    {β ε : ℝ} (hβ : (1 : ℝ) / 10 ≤ β) (hε : 0 < ε) :
    fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε) ≤
      blockPeierlsConst * Real.exp (-β * ε / 2) := by
  have hβ0 : 0 < β := by linarith
  -- Step 1: Reduce the 32-link probability to the 17-link axial-gauge integral via Faddeev–Popov
  have hprob_eq :
      fullBlockWilsonProb32 β (blockPlaqLargeFieldEvent ε) =
        (∫ V in axialConfigOfFin17 ⁻¹' blockPlaqLargeFieldEvent ε,
            blockBoltzWeight β V ∂blockHaar17) / blockPartitionZ β := by
    unfold fullBlockWilsonProb32
    rw [fullBlockPartitionZ32_eq_axial,
      faddeevPopov_block2x2x2x2_setIntegral
        (measurableSet_blockPlaqLargeFieldEvent ε)
        (isGaugeInvariantSet_blockPlaqLargeFieldEvent ε)
        (fullBlockBoltzWeight32_gauge_invariant β)
        (integrable_fullBlockBoltzWeight32 β)]
    rfl
  rw [hprob_eq]
  -- Step 2: Bound the numerator by `exp (-β * ε / 2) * ((2 / π) * I(β / 16)) ^ 17`
  have hax_meas : Measurable axialConfigOfFin17 :=
    measurable_pi_iff.mpr fun e => (continuous_axialConfigOfFin17_eval e).measurable
  have hpre_meas : MeasurableSet (axialConfigOfFin17 ⁻¹' blockPlaqLargeFieldEvent ε) :=
    (measurableSet_blockPlaqLargeFieldEvent ε).preimage hax_meas
  have hnum :
      ∫ V in axialConfigOfFin17 ⁻¹' blockPlaqLargeFieldEvent ε,
          blockBoltzWeight β V ∂blockHaar17 ≤
        Real.exp (-β * ε / 2) * ((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) ^ 17 := by
    rw [← blockHaar17_integral_exp_sum_defect (β / 16), ← integral_const_mul]
    have hint_rhs :
        Integrable (fun V : Fin 17 → SU2 =>
          Real.exp (-β * ε / 2) *
            Real.exp (-(β / 16) * ∑ i : Fin 17, (1 - SU2.halfTr (V i)))) blockHaar17 :=
      (integrable_exp_sum_defect (by linarith)).const_mul _
    calc ∫ V in axialConfigOfFin17 ⁻¹' blockPlaqLargeFieldEvent ε,
            blockBoltzWeight β V ∂blockHaar17
        ≤ ∫ V in axialConfigOfFin17 ⁻¹' blockPlaqLargeFieldEvent ε,
            Real.exp (-β * ε / 2) *
              Real.exp (-(β / 16) * ∑ i : Fin 17, (1 - SU2.halfTr (V i))) ∂blockHaar17 := by
          apply setIntegral_mono_on (integrable_blockBoltzWeight hβ0.le).integrableOn
            hint_rhs.integrableOn hpre_meas
          intro V hV
          rcases hV with ⟨p₀, hp₀⟩
          have hdef_ge : ε ≤ blockWilsonDefect (axialConfigOfFin17 V) := by
            unfold blockWilsonDefect
            have hsingle :
                1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice (axialConfigOfFin17 V) p₀) ≤
                  ∑ p : Plaq4,
                    (1 - SU2.halfTr (plaqHolonomy block2x2x2x2Lattice (axialConfigOfFin17 V) p)) :=
              Finset.single_le_sum
                (fun p _ => one_sub_halfTr_nonneg _)
                (Finset.mem_univ p₀)
            linarith
          have hl2 := sum_free_le_eight_blockWilsonDefect V
          unfold blockBoltzWeight
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith
      _ ≤ ∫ V,
            Real.exp (-β * ε / 2) *
              Real.exp (-(β / 16) * ∑ i : Fin 17, (1 - SU2.halfTr (V i))) ∂blockHaar17 := by
          apply setIntegral_le_integral hint_rhs
          filter_upwards with V
          exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  -- Step 3: Lower-bound the denominator by `((2 / π) * I(10 * β)) ^ 17`
  have hden :
      ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 ≤ blockPartitionZ β := by
    rw [← blockHaar17_integral_exp_sum_defect (10 * β)]
    unfold blockPartitionZ
    apply integral_mono (integrable_exp_sum_defect (by linarith)) (integrable_blockBoltzWeight hβ0.le)
    intro V
    unfold blockBoltzWeight
    apply Real.exp_le_exp.mpr
    have hup := blockWilsonDefect_le_ten_sum_free V
    nlinarith
  have hI10_pos : 0 < s3BoltzDefectIntegral (10 * β) :=
    s3BoltzDefectIntegral_pos (by linarith)
  have hden_pos : 0 < ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 := by positivity
  have hI16_nn : 0 ≤ s3BoltzDefectIntegral (β / 16) := by
    unfold s3BoltzDefectIntegral
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u _
    exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hratio_le :
      (((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) /
        ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β))) ^ 17 ≤ blockPeierlsConst := by
    have h2pi : (2 / Real.pi : ℝ) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ h2pi]
    unfold blockPeierlsConst
    apply pow_le_pow_left₀ (div_nonneg hI16_nn hI10_pos.le)
    exact s3BoltzDefectIntegral_ratio_block hβ
  have hnum_nn :
      0 ≤ Real.exp (-β * ε / 2) * ((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) ^ 17 :=
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (mul_nonneg (by positivity) hI16_nn) 17)
  calc (∫ V in axialConfigOfFin17 ⁻¹' blockPlaqLargeFieldEvent ε,
            blockBoltzWeight β V ∂blockHaar17) / blockPartitionZ β
      ≤ (Real.exp (-β * ε / 2) * ((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) ^ 17) /
          ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β)) ^ 17 :=
        div_le_div₀ hnum_nn hnum hden_pos hden
    _ = (((2 / Real.pi) * s3BoltzDefectIntegral (β / 16)) /
          ((2 / Real.pi) * s3BoltzDefectIntegral (10 * β))) ^ 17 * Real.exp (-β * ε / 2) := by
        rw [div_pow]
        ring
    _ ≤ blockPeierlsConst * Real.exp (-β * ε / 2) :=
        mul_le_mul_of_nonneg_right hratio_le (Real.exp_pos _).le

-- ============================================================================
-- Section 5: All-Scales Summability & UV Extinction at the 4D `SU(2)` Running Coupling
-- ============================================================================

/-- Scale-by-scale domination of the 32-link gauge-invariant plaquette large-field probability
    by `blockPeierlsConst * exp (-(2 * ε) / g_k²)` (3× sharper exponent than Cycle 1). -/
theorem su2_32link_gauge_invariant_plaq_peierls_le_balaban
    {g₀Sq ε : ℝ} (hg0 : 0 < g₀Sq) (hg40 : g₀Sq ≤ 40) (hε : 0 < ε) (k : ℕ) :
    fullBlockWilsonProb32 (su2RunningBeta g₀Sq k) (blockPlaqLargeFieldEvent ε) ≤
      blockPeierlsConst * Real.exp (-(2 * ε) / gSq (ymBeta0 2) g₀Sq k) := by
  have hβk := su2RunningBeta_ge_tenth hg0 hg40 k
  have hpeierls := su2_32link_gauge_invariant_plaq_peierls_beta_independent hβk hε
  have hexp_eq :
      -(su2RunningBeta g₀Sq k) * ε / 2 = -(2 * ε) / gSq (ymBeta0 2) g₀Sq k := by
    unfold su2RunningBeta
    ring
  rw [hexp_eq] at hpeierls
  exact hpeierls

/-- **HEADLINE ALL-SCALES THEOREM (`su2_32link_gauge_invariant_plaq_peierls_summable_all_scales`):**
    At the 4D `SU(2)` asymptotic-freedom running coupling `β_k = 4 / g_k²`
    (for all `0 < g₀Sq ≤ 40` and all `ε > 0`, non-vacuous for `0 < ε < 2`), the actual
    32-link gauge-invariant plaquette large-field probabilities are `Summable` over all
    RG scales `k : ℕ`, satisfy the explicit closed-form geometric series upper bound with
    3× sharper exponent `-(2 * ε) / g_k²`, and tend to `0` as `k → ∞`. -/
theorem su2_32link_gauge_invariant_plaq_peierls_summable_all_scales
    {g₀Sq ε : ℝ} (hg0 : 0 < g₀Sq) (hg40 : g₀Sq ≤ 40) (hε : 0 < ε) :
    Summable (fun k : ℕ =>
      fullBlockWilsonProb32 (su2RunningBeta g₀Sq k) (blockPlaqLargeFieldEvent ε)) ∧
    (∑' k : ℕ, fullBlockWilsonProb32 (su2RunningBeta g₀Sq k) (blockPlaqLargeFieldEvent ε)) ≤
      blockPeierlsConst *
        (Real.exp (-(2 * ε) / g₀Sq) /
          (1 - Real.exp (-2 * (2 * ε) * ymBeta0 2 * Real.log 2))) ∧
    Tendsto (fun k : ℕ =>
      fullBlockWilsonProb32 (su2RunningBeta g₀Sq k) (blockPlaqLargeFieldEvent ε))
      atTop (𝓝 0) := by
  have hc : 0 < (2 * ε : ℝ) := by positivity
  have hsum_lf : Summable (fun k : ℕ =>
      blockPeierlsConst * Real.exp (-(2 * ε) / gSq (ymBeta0 2) g₀Sq k)) :=
    (summable_largeFieldErr hc ymBeta0_two_pos hg0).mul_left blockPeierlsConst
  have hsum_prob : Summable (fun k : ℕ =>
      fullBlockWilsonProb32 (su2RunningBeta g₀Sq k) (blockPlaqLargeFieldEvent ε)) :=
    Summable.of_nonneg_of_le
      (fun k => fullBlockWilsonProb32_nonneg (su2RunningBeta_ge_tenth hg0 hg40 k) _)
      (fun k => su2_32link_gauge_invariant_plaq_peierls_le_balaban hg0 hg40 hε k)
      hsum_lf
  refine ⟨hsum_prob, ?_, hsum_prob.tendsto_atTop_zero⟩
  calc ∑' k : ℕ, fullBlockWilsonProb32 (su2RunningBeta g₀Sq k) (blockPlaqLargeFieldEvent ε)
      ≤ ∑' k : ℕ, blockPeierlsConst * Real.exp (-(2 * ε) / gSq (ymBeta0 2) g₀Sq k) :=
        Summable.tsum_le_tsum
          (fun k => su2_32link_gauge_invariant_plaq_peierls_le_balaban hg0 hg40 hε k)
          hsum_prob hsum_lf
    _ = blockPeierlsConst * ∑' k : ℕ, Real.exp (-(2 * ε) / gSq (ymBeta0 2) g₀Sq k) :=
        tsum_mul_left
    _ = blockPeierlsConst *
          (Real.exp (-(2 * ε) / g₀Sq) /
            (1 - Real.exp (-2 * (2 * ε) * ymBeta0 2 * Real.log 2))) := by
        rw [tsum_largeFieldErr hc ymBeta0_two_pos hg0]

-- ============================================================================
-- Section 6: Axiom Footprint Verification
-- ============================================================================

#print axioms axialGaugeOfConfig_origin
#print axioms gaugeTransform_axialGaugeOfConfig_isAxialGauge
#print axioms continuous_axialGaugeOfConfig
#print axioms measurable_axialGaugeOfConfig
#print axioms faddeevPopov_block2x2x2x2_exact
#print axioms faddeevPopov_block2x2x2x2_setIntegral
#print axioms fullBlockPartitionZ32_eq_axial
#print axioms fullBlockPartitionZ32_two_sided_scaling
#print axioms su2_32link_gauge_invariant_plaq_peierls_beta_independent
#print axioms su2_32link_gauge_invariant_plaq_peierls_summable_all_scales

end MathIR.YM.SU2GaugeInvariantBlockFaddeevPopovPeierls
