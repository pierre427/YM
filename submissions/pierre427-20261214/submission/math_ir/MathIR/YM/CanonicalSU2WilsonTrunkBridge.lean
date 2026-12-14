/-
  MathIR/YM/CanonicalSU2WilsonTrunkBridge.lean
  --------------------------------------------
  Canonical Equivalence & Exact Measure/Expectation/Action Transport Between the Two
  Main `SU(2)` Wilson Measure Trunks (`leanprover/lean4:v4.32.0`, Mathlib-backed,
  zero `sorry`, zero custom axioms, zero warnings, standard axioms only).

  Audit context:
  Across `MathIR/YM/`, two primary `SU(2)` Wilson lattice gauge trunks account for the
  bulk of downstream theorems:
  - **Trunk A (`MathIR.YM.SU2PhysicalWilson`):** unit-quaternion `SU2` backed by
    `Quaternion ℝ`, `canonicalHaarSU2`, `FiniteLattice` (indexed by `Fin V`, `Fin E`,
    `Fin P`), `prodHaarMeasure`, `wilsonAction` (with `β` included), `wilsonBoltzmann`,
    `wilsonZ`, `wilsonExpect`, `wilsonMeasure`. (Already bridged to `SU2Mat` and the
    exact Weyl semicircle law in `MathIR.YM.CanonicalSU2WilsonMeasure`.)
  - **Trunk B (`MathIR.YM.SU2WilsonMeasureAndGauge` + `MathIR.YM.SU2ProductHaarWilsonMeasure`):**
    4-component unit-quaternion `SU2` (`a0, a1, a2, a3` with opposite cross-product sign
    matching the `M₂(ℂ)` Pauli matrix representation `toMat2`), `SU2Haar.su2Haar`,
    `FiniteLattice` (arbitrary `[Fintype V]`, `[Fintype L]`, `plaqs : Finset (Plaq src dst)`),
    `SU2Haar.prodHaar`, `wilsonAction` (without `β`), `wilsonWeight`, `wilsonZ`,
    `wilsonExpect`, `wilsonMeasure`.

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Exact Lie-Group, Topological, and Measurable Equivalence (`SU2Gauge ≃ SU2Phys`):**
     - `su2MulEquiv : SU2Gauge ≃* SU2Phys` sending `(a0, a1, a2, a3) ↦ ⟨a0, -a1, -a2, -a3⟩`
       (the sign flip on imaginary coordinates reconciles the opposite quaternion
       multiplication convention of `toMat2` with `Quaternion ℝ`), preserving `halfTr`.
     - `su2Homeomorph : SU2Gauge ≃ₜ SU2Phys` and `su2MeasurableEquiv : SU2Gauge ≃ᵐ SU2Phys`.
  2. **Exact Haar and Product Haar Measure Transport:**
     - `map_su2Haar_eq_canonicalHaarSU2` and `map_canonicalHaarSU2_eq_su2Haar` (via
       uniqueness of left-invariant probability Haar measure on compact `SU(2)`).
     - `measurePreserving_gaugeToPhys`, `measurePreserving_physToGauge`.
     - `configMeasurableEquiv E : (Fin E → SU2Gauge) ≃ᵐ GaugeConfig E` and
       `measurePreserving_configToPhys`, `measurePreserving_configToGauge` equating
       `SU2Haar.prodHaar (Fin E)` with `prodHaarMeasure E canonicalHaarSU2`.
  3. **Exact Action, Boltzmann Weight, Partition Function, Expectation, and Wilson Measure
     Transport (Both Directions):**
     - **Trunk A → Trunk B (`L : SU2PhysicalWilson.FiniteLattice` with distinct plaquettes):**
       exact equivariance of `gaugeTransform` ↔ `applyGauge`, `plaqHolonomy`, `wilsonAction`,
       `wilsonBoltzmann` ↔ `wilsonWeight`, `wilsonZ`, `wilsonExpect`, and pushforward
       equality of normalized probability measures `wilsonMeasure` in both directions.
     - **Trunk B → Trunk A (arbitrary `Λ : SU2WilsonMeasureAndGauge.FiniteLattice`):**
       unconditional embedding `gaugeLatticeToPhys Λ : SU2PhysicalWilson.FiniteLattice`
       and `gaugeLatticeConfigEquiv Λ : (Λ.L → SU2Gauge) ≃ᵐ GaugeConfig (gaugeLatticeToPhys Λ).E`
       with exact transport of `prodHaar`, `wilsonAction`, `wilsonWeight` ↔ `wilsonBoltzmann`,
       `wilsonZ`, `wilsonExpect`, and `wilsonMeasure` (no extra injectivity hypothesis needed).

  `what_it_does_not_establish`:
  - Does not construct the infinite-volume limit, continuum limit, or mass gap of 4D `SU(2)`
    Yang–Mills theory (`scope: "exploratory_research"`).
-/

import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2ProductHaarWilsonMeasure
import MathIR.YM.SU2WilsonMeasureAndGaugeBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure

namespace MathIR.YM.CanonicalSU2WilsonTrunkBridge

noncomputable section

-- ============================================================================
-- Section 1: Exact Group, Topological, and Measurable Equivalence of SU(2)
-- ============================================================================

/-- Trunk A `SU(2)` type (`MathIR.YM.SU2PhysicalWilson.SU2`, backed by `Quaternion ℝ`). -/
abbrev SU2Phys : Type := MathIR.YM.SU2PhysicalWilson.SU2

/-- Trunk B `SU(2)` type (`MathIR.YM.SU2WilsonMeasureAndGauge.SU2`, 4-component unit sphere). -/
abbrev SU2Gauge : Type := MathIR.YM.SU2WilsonMeasureAndGauge.SU2

/-- Canonical map `SU2Gauge → SU2Phys` sending `(a0, a1, a2, a3) ↦ ⟨a0, -a1, -a2, -a3⟩`.
    Negating the imaginary coordinates reconciles the opposite cross-product sign of
    `SU2WilsonMeasureAndGauge.SU2.mul` (chosen for `toMat2`) with `Quaternion ℝ`. -/
def gaugeToPhys (q : SU2Gauge) : SU2Phys where
  val := ⟨q.a0, -q.a1, -q.a2, -q.a3⟩
  normSq_eq_one := by
    have hq := q.norm_sq
    rw [Quaternion.normSq_def']
    dsimp only
    linarith [sq q.a0, sq q.a1, sq q.a2, sq q.a3]

/-- Inverse map `SU2Phys → SU2Gauge` sending `u ↦ (u.re, -u.imI, -u.imJ, -u.imK)`. -/
def physToGauge (u : SU2Phys) : SU2Gauge where
  a0 := u.val.re
  a1 := -u.val.imI
  a2 := -u.val.imJ
  a3 := -u.val.imK
  norm_sq := by
    have hu := u.normSq_eq_one
    rw [Quaternion.normSq_def'] at hu
    linarith [sq u.val.re, sq u.val.imI, sq u.val.imJ, sq u.val.imK]

@[simp] lemma physToGauge_gaugeToPhys (q : SU2Gauge) : physToGauge (gaugeToPhys q) = q := by
  ext <;> simp [physToGauge, gaugeToPhys]

@[simp] lemma gaugeToPhys_physToGauge (u : SU2Phys) : gaugeToPhys (physToGauge u) = u := by
  apply MathIR.YM.SU2PhysicalWilson.SU2.ext
  ext <;> simp [gaugeToPhys, physToGauge]

lemma gaugeToPhys_one : gaugeToPhys (1 : SU2Gauge) = (1 : SU2Phys) := by
  apply MathIR.YM.SU2PhysicalWilson.SU2.ext
  ext <;> simp [gaugeToPhys, SU2Haar.one_def, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.one] <;> rfl

lemma gaugeToPhys_mul (p q : SU2Gauge) :
    gaugeToPhys (p * q) = gaugeToPhys p * gaugeToPhys q := by
  apply MathIR.YM.SU2PhysicalWilson.SU2.ext
  ext <;>
    simp [gaugeToPhys, SU2Haar.mul_def, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.mul] <;>
    ring

lemma gaugeToPhys_inv (q : SU2Gauge) : gaugeToPhys (q⁻¹) = (gaugeToPhys q)⁻¹ := by
  apply MathIR.YM.SU2PhysicalWilson.SU2.ext
  ext <;> simp [gaugeToPhys, SU2Haar.inv_def, MathIR.YM.SU2WilsonMeasureAndGauge.SU2.inv]

/-- Exact group isomorphism `SU2Gauge ≃* SU2Phys`. -/
def su2MulEquiv : SU2Gauge ≃* SU2Phys where
  toFun := gaugeToPhys
  invFun := physToGauge
  left_inv := physToGauge_gaugeToPhys
  right_inv := gaugeToPhys_physToGauge
  map_mul' := gaugeToPhys_mul

/-- Exact preservation of the half-trace `(1/2) Re Tr` under `gaugeToPhys`. -/
@[simp] lemma halfTr_gaugeToPhys (q : SU2Gauge) :
    MathIR.YM.SU2PhysicalWilson.halfTr (gaugeToPhys q) =
      MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr q := rfl

/-- Exact preservation of the half-trace `(1/2) Re Tr` under `physToGauge`. -/
@[simp] lemma halfTr_physToGauge (u : SU2Phys) :
    MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr (physToGauge u) =
      MathIR.YM.SU2PhysicalWilson.halfTr u := rfl

lemma continuous_gaugeToPhys : Continuous gaugeToPhys := by
  rw [MathIR.YM.SU2PhysicalWilson.SU2.isInducing_val.continuous_iff]
  have hcomp :
      MathIR.YM.SU2PhysicalWilson.SU2.val ∘ gaugeToPhys =
        fun q : SU2Gauge =>
          (⟨q.a0, -q.a1, -q.a2, -q.a3⟩ : Quaternion ℝ) := rfl
  rw [hcomp]
  have hcont_tuple :
      Continuous (fun q : SU2Gauge =>
        Quaternion.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 ![q.a0, -q.a1, -q.a2, -q.a3])) := by
    refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact SU2Haar.continuous_a0
    · exact SU2Haar.continuous_a1.neg
    · exact SU2Haar.continuous_a2.neg
    · exact SU2Haar.continuous_a3.neg
  have heq :
      (fun q : SU2Gauge =>
        Quaternion.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 ![q.a0, -q.a1, -q.a2, -q.a3])) =
      (fun q : SU2Gauge => (⟨q.a0, -q.a1, -q.a2, -q.a3⟩ : Quaternion ℝ)) := by
    funext q
    ext <;> rfl
  rwa [heq] at hcont_tuple

lemma continuous_physToGauge : Continuous physToGauge := by
  rw [SU2Haar.isInducing_toVec4.continuous_iff]
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact Quaternion.continuous_re.comp MathIR.YM.SU2PhysicalWilson.SU2.continuous_val
  · exact (Quaternion.continuous_imI.comp MathIR.YM.SU2PhysicalWilson.SU2.continuous_val).neg
  · exact (Quaternion.continuous_imJ.comp MathIR.YM.SU2PhysicalWilson.SU2.continuous_val).neg
  · exact (Quaternion.continuous_imK.comp MathIR.YM.SU2PhysicalWilson.SU2.continuous_val).neg

/-- Exact homeomorphism `SU2Gauge ≃ₜ SU2Phys`. -/
def su2Homeomorph : SU2Gauge ≃ₜ SU2Phys where
  toFun := gaugeToPhys
  invFun := physToGauge
  left_inv := physToGauge_gaugeToPhys
  right_inv := gaugeToPhys_physToGauge
  continuous_toFun := continuous_gaugeToPhys
  continuous_invFun := continuous_physToGauge

/-- Exact Borel measurable equivalence `SU2Gauge ≃ᵐ SU2Phys`. -/
def su2MeasurableEquiv : SU2Gauge ≃ᵐ SU2Phys :=
  su2Homeomorph.toMeasurableEquiv

@[simp] lemma su2MeasurableEquiv_apply (q : SU2Gauge) :
    su2MeasurableEquiv q = gaugeToPhys q := rfl

@[simp] lemma su2MeasurableEquiv_symm_apply (u : SU2Phys) :
    su2MeasurableEquiv.symm u = physToGauge u := rfl

-- ============================================================================
-- Section 2: Exact Haar and Product Haar Measure Transport
-- ============================================================================

/-- Pushforward of Trunk B Haar measure `SU2Haar.su2Haar` along `gaugeToPhys` equals
    Trunk A canonical Haar measure `canonicalHaarSU2`. -/
theorem map_su2Haar_eq_canonicalHaarSU2 :
    Measure.map gaugeToPhys SU2Haar.su2Haar =
      MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 := by
  let ν : Measure SU2Phys := Measure.map gaugeToPhys SU2Haar.su2Haar
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map continuous_gaugeToPhys.measurable.aemeasurable
  haveI : ν.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    have hcomp :
        (fun u : SU2Phys => g * u) ∘ gaugeToPhys =
          gaugeToPhys ∘ (fun q : SU2Gauge => physToGauge g * q) := by
      funext q
      simp [gaugeToPhys_mul]
    calc
      Measure.map (g * ·) ν
          = Measure.map ((g * ·) ∘ gaugeToPhys) SU2Haar.su2Haar :=
            Measure.map_map (continuous_const_mul g).measurable continuous_gaugeToPhys.measurable
      _ = Measure.map (gaugeToPhys ∘ (physToGauge g * ·)) SU2Haar.su2Haar := by rw [hcomp]
      _ = Measure.map gaugeToPhys (Measure.map (physToGauge g * ·) SU2Haar.su2Haar) :=
            (Measure.map_map continuous_gaugeToPhys.measurable
              (continuous_const_mul (physToGauge g)).measurable).symm
      _ = Measure.map gaugeToPhys SU2Haar.su2Haar := by
            rw [(measurePreserving_mul_left SU2Haar.su2Haar (physToGauge g)).map_eq]
  exact ((Measure.haarMeasure_eq_iff su2PositiveCompactUniv ν).mpr
    (by simp [su2PositiveCompactUniv])).symm

/-- Pushforward of Trunk A `canonicalHaarSU2` along `physToGauge` equals Trunk B `su2Haar`. -/
theorem map_canonicalHaarSU2_eq_su2Haar :
    Measure.map physToGauge MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 =
      SU2Haar.su2Haar := by
  rw [← map_su2Haar_eq_canonicalHaarSU2,
      Measure.map_map continuous_physToGauge.measurable continuous_gaugeToPhys.measurable]
  have hcomp : physToGauge ∘ gaugeToPhys = id := funext physToGauge_gaugeToPhys
  rw [hcomp, Measure.map_id]

/-- `gaugeToPhys` is measure-preserving from `SU2Haar.su2Haar` to `canonicalHaarSU2`. -/
theorem measurePreserving_gaugeToPhys :
    MeasurePreserving gaugeToPhys SU2Haar.su2Haar
      MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 :=
  ⟨continuous_gaugeToPhys.measurable, map_su2Haar_eq_canonicalHaarSU2⟩

/-- `physToGauge` is measure-preserving from `canonicalHaarSU2` to `SU2Haar.su2Haar`. -/
theorem measurePreserving_physToGauge :
    MeasurePreserving physToGauge MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2
      SU2Haar.su2Haar :=
  ⟨continuous_physToGauge.measurable, map_canonicalHaarSU2_eq_su2Haar⟩

/-- Exact Haar integral transport between Trunk A and Trunk B. -/
theorem integral_canonicalHaarSU2_eq_su2Haar (f : SU2Phys → ℝ) :
    ∫ u, f u ∂MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 =
      ∫ q, f (gaugeToPhys q) ∂SU2Haar.su2Haar := by
  exact (measurePreserving_gaugeToPhys.integral_comp
    su2MeasurableEquiv.measurableEmbedding f).symm

/-- Configuration-space measurable equivalence `(Fin E → SU2Gauge) ≃ᵐ GaugeConfig E`. -/
def configMeasurableEquiv (E : ℕ) :
    (Fin E → SU2Gauge) ≃ᵐ MathIR.YM.SU2PhysicalWilson.GaugeConfig E :=
  MeasurableEquiv.piCongrRight (fun _ : Fin E => su2MeasurableEquiv)

@[simp] lemma configMeasurableEquiv_apply {E : ℕ} (U : Fin E → SU2Gauge) (e : Fin E) :
    configMeasurableEquiv E U e = gaugeToPhys (U e) := rfl

@[simp] lemma configMeasurableEquiv_symm_apply {E : ℕ}
    (V : MathIR.YM.SU2PhysicalWilson.GaugeConfig E) (e : Fin E) :
    (configMeasurableEquiv E).symm V e = physToGauge (V e) := rfl

/-- `configMeasurableEquiv E` is measure-preserving from `SU2Haar.prodHaar (Fin E)`
    to `prodHaarMeasure E canonicalHaarSU2`. -/
theorem measurePreserving_configToPhys (E : ℕ) :
    MeasurePreserving (configMeasurableEquiv E) (SU2Haar.prodHaar (Fin E))
      (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) := by
  unfold SU2Haar.prodHaar MathIR.YM.SU2PhysicalWilson.prodHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin E => SU2Haar.su2Haar)
    (fun _ : Fin E => MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
    (fun _ => measurePreserving_gaugeToPhys)

/-- `(configMeasurableEquiv E).symm` is measure-preserving from
    `prodHaarMeasure E canonicalHaarSU2` to `SU2Haar.prodHaar (Fin E)`. -/
theorem measurePreserving_configToGauge (E : ℕ) :
    MeasurePreserving (configMeasurableEquiv E).symm
      (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
      (SU2Haar.prodHaar (Fin E)) := by
  unfold SU2Haar.prodHaar MathIR.YM.SU2PhysicalWilson.prodHaarMeasure
  exact MeasureTheory.measurePreserving_pi
    (fun _ : Fin E => MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)
    (fun _ : Fin E => SU2Haar.su2Haar)
    (fun _ => measurePreserving_physToGauge)

theorem map_prodHaar_eq_prodHaarMeasure (E : ℕ) :
    Measure.map (configMeasurableEquiv E) (SU2Haar.prodHaar (Fin E)) =
      MathIR.YM.SU2PhysicalWilson.prodHaarMeasure E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2 :=
  (measurePreserving_configToPhys E).map_eq

theorem map_prodHaarMeasure_eq_prodHaar (E : ℕ) :
    Measure.map (configMeasurableEquiv E).symm
      (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) =
      SU2Haar.prodHaar (Fin E) :=
  (measurePreserving_configToGauge E).map_eq

-- ============================================================================
-- Section 3: Exact Transport on Trunk A Lattices (`SU2PhysicalWilson.FiniteLattice`)
-- ============================================================================

/-- Convert a Trunk A plaquette `p : Fin L.P` into a Trunk B `Plaq L.src L.dst`. -/
def physPlaqToGauge (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice) (p : Fin L.P) :
    MathIR.YM.SU2WilsonMeasureAndGauge.Plaq L.src L.dst where
  e1 := ⟨L.plaqEdges p 0, L.plaqSigns p 0⟩
  e2 := ⟨L.plaqEdges p 1, L.plaqSigns p 1⟩
  e3 := ⟨L.plaqEdges p 2, L.plaqSigns p 2⟩
  e4 := ⟨L.plaqEdges p 3, L.plaqSigns p 3⟩
  h12 := (L.plaqClosed p).1
  h23 := (L.plaqClosed p).2.1
  h34 := (L.plaqClosed p).2.2.1
  h41 := (L.plaqClosed p).2.2.2

/-- The `Finset` of Trunk B plaquettes associated to a Trunk A `FiniteLattice`. -/
def physPlaqFinset (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice) :
    Finset (MathIR.YM.SU2WilsonMeasureAndGauge.Plaq L.src L.dst) := by
  classical
  exact Finset.univ.image (physPlaqToGauge L)

/-- Exact local gauge-transformation equivariance between Trunk B `gaugeTransform`
    and Trunk A `applyGauge`. -/
theorem configToPhys_gaugeTransform (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (g : Fin L.V → SU2Gauge) (U : Fin L.E → SU2Gauge) :
    configMeasurableEquiv L.E (gaugeTransform L.src L.dst g U) =
      applyGauge L (fun v => gaugeToPhys (g v)) (configMeasurableEquiv L.E U) := by
  funext e
  simp only [configMeasurableEquiv_apply, gaugeTransform, applyGauge]
  change gaugeToPhys (g (L.src e) * (U e * (g (L.dst e))⁻¹)) =
    gaugeToPhys (g (L.src e)) * gaugeToPhys (U e) * (gaugeToPhys (g (L.dst e)))⁻¹
  rw [gaugeToPhys_mul, gaugeToPhys_mul, gaugeToPhys_inv, mul_assoc]

lemma orientedLink_configToPhys (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (U : Fin L.E → SU2Gauge) (e : Fin L.E) (s : Bool) :
    orientedLink (configMeasurableEquiv L.E U) e s =
      gaugeToPhys (OrientedLink.eval U (⟨e, s⟩ : OrientedLink L.src L.dst)) := by
  cases s with
  | true => rfl
  | false =>
    simp only [orientedLink, OrientedLink.eval, Bool.false_eq_true, ↓reduceIte,
      configMeasurableEquiv_apply]
    rw [← SU2Haar.inv_def, gaugeToPhys_inv]

/-- Exact plaquette holonomy correspondence between Trunk A and Trunk B. -/
theorem plaqHolonomy_configToPhys (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (U : Fin L.E → SU2Gauge) (p : Fin L.P) :
    MathIR.YM.SU2PhysicalWilson.plaqHolonomy L (configMeasurableEquiv L.E U) p =
      gaugeToPhys (MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy U (physPlaqToGauge L p)) := by
  unfold MathIR.YM.SU2PhysicalWilson.plaqHolonomy
    MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy physPlaqToGauge
  simp only [orientedLink_configToPhys]
  change
    gaugeToPhys (OrientedLink.eval U ⟨L.plaqEdges p 0, L.plaqSigns p 0⟩) *
      gaugeToPhys (OrientedLink.eval U ⟨L.plaqEdges p 1, L.plaqSigns p 1⟩) *
      gaugeToPhys (OrientedLink.eval U ⟨L.plaqEdges p 2, L.plaqSigns p 2⟩) *
      gaugeToPhys (OrientedLink.eval U ⟨L.plaqEdges p 3, L.plaqSigns p 3⟩) =
    gaugeToPhys
      (OrientedLink.eval U ⟨L.plaqEdges p 0, L.plaqSigns p 0⟩ *
        (OrientedLink.eval U ⟨L.plaqEdges p 1, L.plaqSigns p 1⟩ *
          (OrientedLink.eval U ⟨L.plaqEdges p 2, L.plaqSigns p 2⟩ *
            OrientedLink.eval U ⟨L.plaqEdges p 3, L.plaqSigns p 3⟩)))
  simp only [gaugeToPhys_mul, mul_assoc]

/-- Exact plaquette half-trace correspondence between Trunk A and Trunk B. -/
theorem halfTr_plaqHolonomy_configToPhys (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (U : Fin L.E → SU2Gauge) (p : Fin L.P) :
    MathIR.YM.SU2PhysicalWilson.halfTr
        (MathIR.YM.SU2PhysicalWilson.plaqHolonomy L (configMeasurableEquiv L.E U) p) =
      MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr
        (MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy U (physPlaqToGauge L p)) := by
  rw [plaqHolonomy_configToPhys, halfTr_gaugeToPhys]

/-- Exact Wilson action correspondence (noting Trunk A includes `β` in `wilsonAction`,
    while Trunk B multiplies by `β` in `wilsonWeight`). -/
theorem wilsonAction_configToPhys (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (U : Fin L.E → SU2Gauge) :
    MathIR.YM.SU2PhysicalWilson.wilsonAction β L (configMeasurableEquiv L.E U) =
      β * MathIR.YM.SU2WilsonMeasureAndGauge.wilsonAction (physPlaqFinset L) U := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonAction
    MathIR.YM.SU2WilsonMeasureAndGauge.wilsonAction physPlaqFinset
  congr 1
  classical
  rw [Finset.sum_image (fun a _ b _ hab => hInj hab)]
  exact Finset.sum_congr rfl fun p _ => halfTr_plaqHolonomy_configToPhys L U p

/-- Exact Boltzmann weight correspondence between Trunk A `wilsonBoltzmann` and
    Trunk B `wilsonWeight`. -/
theorem wilsonBoltzmann_eq_wilsonWeight (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (U : Fin L.E → SU2Gauge) :
    MathIR.YM.SU2PhysicalWilson.wilsonBoltzmann β L (configMeasurableEquiv L.E U) =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonWeight β (physPlaqFinset L) U := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonBoltzmann
    MathIR.YM.SU2WilsonMeasureAndGauge.wilsonWeight
  rw [wilsonAction_configToPhys β L hInj U]

/-- Exact partition function equality between Trunk A and Trunk B for any base measure `μ₀`
    pushed forward along `configMeasurableEquiv L.E`. -/
theorem wilsonZ_map_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (μ₀ : Measure (Fin L.E → SU2Gauge)) :
    MathIR.YM.SU2PhysicalWilson.wilsonZ β L (Measure.map (configMeasurableEquiv L.E) μ₀) =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ μ₀ β (physPlaqFinset L) := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonZ MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ
  rw [(configMeasurableEquiv L.E).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact wilsonBoltzmann_eq_wilsonWeight β L hInj U

/-- Exact partition function equality on canonical product Haar measures. -/
theorem wilsonZ_prodHaar_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L)) :
    MathIR.YM.SU2PhysicalWilson.wilsonZ β L
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure L.E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ
        (SU2Haar.prodHaar (Fin L.E)) β (physPlaqFinset L) := by
  rw [← map_prodHaar_eq_prodHaarMeasure L.E]
  exact wilsonZ_map_eq β L hInj (SU2Haar.prodHaar (Fin L.E))

/-- Exact Wilson expectation transport for any base measure `μ₀`. -/
theorem wilsonExpect_map_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (μ₀ : Measure (Fin L.E → SU2Gauge))
    (f : MathIR.YM.SU2PhysicalWilson.GaugeConfig L.E → ℝ) :
    MathIR.YM.SU2PhysicalWilson.wilsonExpect β L
        (Measure.map (configMeasurableEquiv L.E) μ₀) f =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect μ₀ β (physPlaqFinset L)
        (fun U => f (configMeasurableEquiv L.E U)) := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonExpect MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect
  rw [wilsonZ_map_eq β L hInj μ₀, (configMeasurableEquiv L.E).measurableEmbedding.integral_map]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [wilsonBoltzmann_eq_wilsonWeight β L hInj U]

/-- Exact Wilson expectation transport on canonical product Haar measures. -/
theorem wilsonExpect_prodHaar_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (f : MathIR.YM.SU2PhysicalWilson.GaugeConfig L.E → ℝ) :
    MathIR.YM.SU2PhysicalWilson.wilsonExpect β L
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure L.E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) f =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect
        (SU2Haar.prodHaar (Fin L.E)) β (physPlaqFinset L)
        (fun U => f (configMeasurableEquiv L.E U)) := by
  rw [← map_prodHaar_eq_prodHaarMeasure L.E]
  exact wilsonExpect_map_eq β L hInj (SU2Haar.prodHaar (Fin L.E)) f

/-- Exact normalized Wilson measure pushforward equality (general base measure `μ₀`):
    pushing Trunk B `wilsonMeasure` forward along `configMeasurableEquiv L.E` equals
    Trunk A `wilsonMeasure`. -/
theorem map_wilsonMeasure_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (μ₀ : Measure (Fin L.E → SU2Gauge)) :
    Measure.map (configMeasurableEquiv L.E)
        (MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure μ₀ β (physPlaqFinset L)) =
      MathIR.YM.SU2PhysicalWilson.wilsonMeasure β L
        (Measure.map (configMeasurableEquiv L.E) μ₀) := by
  have he := (configMeasurableEquiv L.E).measurableEmbedding
  ext s hs
  rw [Measure.map_apply he.measurable hs]
  unfold MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure
    MathIR.YM.SU2PhysicalWilson.wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [wilsonZ_map_eq β L hInj μ₀]
  congr 1
  rw [withDensity_apply _ (he.measurable hs), withDensity_apply _ hs]
  rw [setLIntegral_map hs
    (MathIR.YM.SU2PhysicalWilson.continuous_wilsonBoltzmann β L).measurable.ennreal_ofReal
    he.measurable]
  refine setLIntegral_congr_fun (he.measurable hs) (fun U _ => ?_)
  rw [wilsonBoltzmann_eq_wilsonWeight β L hInj U]

/-- Exact normalized Wilson measure pushforward equality on canonical product Haar measures
    (Trunk B → Trunk A). -/
theorem map_wilsonMeasure_prodHaar_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L)) :
    Measure.map (configMeasurableEquiv L.E)
        (MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure
          (SU2Haar.prodHaar (Fin L.E)) β (physPlaqFinset L)) =
      MathIR.YM.SU2PhysicalWilson.wilsonMeasure β L
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure L.E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) := by
  rw [← map_prodHaar_eq_prodHaarMeasure L.E]
  exact map_wilsonMeasure_eq β L hInj (SU2Haar.prodHaar (Fin L.E))

/-- Exact normalized Wilson measure pushforward equality on canonical product Haar measures
    (Trunk A → Trunk B). -/
theorem map_wilsonMeasure_prodHaar_symm_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L)) :
    Measure.map (configMeasurableEquiv L.E).symm
        (MathIR.YM.SU2PhysicalWilson.wilsonMeasure β L
          (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure L.E
            MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)) =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure
        (SU2Haar.prodHaar (Fin L.E)) β (physPlaqFinset L) := by
  rw [← map_wilsonMeasure_prodHaar_eq β L hInj,
      Measure.map_map (configMeasurableEquiv L.E).symm.measurable
        (configMeasurableEquiv L.E).measurable]
  have hcomp : (configMeasurableEquiv L.E).symm ∘ (configMeasurableEquiv L.E) = id :=
    funext (configMeasurableEquiv L.E).left_inv
  rw [hcomp, Measure.map_id]

/-- Exact Bochner integral transport between the two normalized canonical Wilson measures. -/
theorem integral_wilsonMeasure_prodHaar_eq (β : ℝ)
    (L : MathIR.YM.SU2PhysicalWilson.FiniteLattice)
    (hInj : Function.Injective (physPlaqToGauge L))
    (f : MathIR.YM.SU2PhysicalWilson.GaugeConfig L.E → ℝ) :
    ∫ V, f V ∂(MathIR.YM.SU2PhysicalWilson.wilsonMeasure β L
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure L.E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2)) =
      ∫ U, f (configMeasurableEquiv L.E U)
        ∂(MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure
          (SU2Haar.prodHaar (Fin L.E)) β (physPlaqFinset L)) := by
  rw [← map_wilsonMeasure_prodHaar_eq β L hInj]
  exact (configMeasurableEquiv L.E).measurableEmbedding.integral_map f

-- ============================================================================
-- Section 4: Unconditional Reverse Transport from Any Trunk B `FiniteLattice`
-- ============================================================================

section ReverseTransport

variable (Λ : MathIR.YM.SU2WilsonMeasureAndGauge.FiniteLattice)

/-- Canonical vertex enumeration `Λ.V ≃ Fin (Fintype.card Λ.V)`. -/
def vertexEquiv : Λ.V ≃ Fin (@Fintype.card Λ.V Λ.fintypeV) :=
  letI := Λ.fintypeV
  Fintype.equivFin Λ.V

/-- Canonical link enumeration `Λ.L ≃ Fin (Fintype.card Λ.L)`. -/
def linkEquiv : Λ.L ≃ Fin (@Fintype.card Λ.L Λ.fintypeL) :=
  letI := Λ.fintypeL
  Fintype.equivFin Λ.L

/-- Canonical plaquette enumeration `{p // p ∈ Λ.plaqs} ≃ Fin Λ.plaqs.card`. -/
def plaqEquiv : {p // p ∈ Λ.plaqs} ≃ Fin Λ.plaqs.card :=
  Λ.plaqs.equivFin

/-- Canonical Trunk A `FiniteLattice` constructed from any Trunk B `FiniteLattice` `Λ`. -/
def gaugeLatticeToPhys : MathIR.YM.SU2PhysicalWilson.FiniteLattice where
  V := @Fintype.card Λ.V Λ.fintypeV
  E := @Fintype.card Λ.L Λ.fintypeL
  P := Λ.plaqs.card
  src e := vertexEquiv Λ (Λ.src ((linkEquiv Λ).symm e))
  dst e := vertexEquiv Λ (Λ.dst ((linkEquiv Λ).symm e))
  plaqEdges p i :=
    let q := ((plaqEquiv Λ).symm p).1
    match i with
    | ⟨0, _⟩ => linkEquiv Λ q.e1.link
    | ⟨1, _⟩ => linkEquiv Λ q.e2.link
    | ⟨2, _⟩ => linkEquiv Λ q.e3.link
    | ⟨3, _⟩ => linkEquiv Λ q.e4.link
  plaqSigns p i :=
    let q := ((plaqEquiv Λ).symm p).1
    match i with
    | ⟨0, _⟩ => q.e1.dir
    | ⟨1, _⟩ => q.e2.dir
    | ⟨2, _⟩ => q.e3.dir
    | ⟨3, _⟩ => q.e4.dir
  plaqClosed p := by
    let q := ((plaqEquiv Λ).symm p).1
    have h12 := q.h12
    have h23 := q.h23
    have h34 := q.h34
    have h41 := q.h41
    unfold OrientedLink.startV OrientedLink.endV at h12 h23 h34 h41
    refine ⟨?_, ?_, ?_, ?_⟩
    · split_ifs at h12 ⊢ <;>
        simp only [Equiv.symm_apply_apply] <;>
        exact congrArg (vertexEquiv Λ) h12
    · split_ifs at h23 ⊢ <;>
        simp only [Equiv.symm_apply_apply] <;>
        exact congrArg (vertexEquiv Λ) h23
    · split_ifs at h34 ⊢ <;>
        simp only [Equiv.symm_apply_apply] <;>
        exact congrArg (vertexEquiv Λ) h34
    · split_ifs at h41 ⊢ <;>
        simp only [Equiv.symm_apply_apply] <;>
        exact congrArg (vertexEquiv Λ) h41

/-- Configuration-space measurable equivalence
    `(Λ.L → SU2Gauge) ≃ᵐ GaugeConfig (gaugeLatticeToPhys Λ).E`. -/
def gaugeLatticeConfigEquiv :
    (Λ.L → SU2Gauge) ≃ᵐ
      MathIR.YM.SU2PhysicalWilson.GaugeConfig (gaugeLatticeToPhys Λ).E :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (gaugeLatticeToPhys Λ).E => SU2Gauge)
      (linkEquiv Λ)).trans (configMeasurableEquiv (gaugeLatticeToPhys Λ).E)

@[simp] lemma gaugeLatticeConfigEquiv_apply (U : Λ.L → SU2Gauge)
    (e : Fin (gaugeLatticeToPhys Λ).E) :
    gaugeLatticeConfigEquiv Λ U e = gaugeToPhys (U ((linkEquiv Λ).symm e)) := by
  simp [gaugeLatticeConfigEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

/-- `gaugeLatticeConfigEquiv Λ` preserves canonical product Haar measure. -/
theorem measurePreserving_gaugeLatticeConfigEquiv :
    MeasurePreserving (gaugeLatticeConfigEquiv Λ)
      (@SU2Haar.prodHaar Λ.L Λ.fintypeL)
      (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (gaugeLatticeToPhys Λ).E
        MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) := by
  letI : Fintype Λ.L := Λ.fintypeL
  have h1 :
      MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (gaugeLatticeToPhys Λ).E => SU2Gauge)
          (linkEquiv Λ))
        (SU2Haar.prodHaar Λ.L)
        (SU2Haar.prodHaar (Fin (gaugeLatticeToPhys Λ).E)) := by
    unfold SU2Haar.prodHaar
    exact MeasureTheory.measurePreserving_piCongrLeft
      (fun _ : Fin (gaugeLatticeToPhys Λ).E => SU2Haar.su2Haar) (linkEquiv Λ)
  exact (measurePreserving_configToPhys (gaugeLatticeToPhys Λ).E).comp h1

/-- Exact plaquette holonomy correspondence for `gaugeLatticeToPhys Λ`. -/
theorem plaqHolonomy_gaugeLatticeConfigEquiv (U : Λ.L → SU2Gauge)
    (p : Fin (gaugeLatticeToPhys Λ).P) :
    MathIR.YM.SU2PhysicalWilson.plaqHolonomy (gaugeLatticeToPhys Λ)
        (gaugeLatticeConfigEquiv Λ U) p =
      gaugeToPhys (MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy U
        ((plaqEquiv Λ).symm p).1) := by
  let q := ((plaqEquiv Λ).symm p).1
  have hori : ∀ (e : OrientedLink Λ.src Λ.dst),
      orientedLink (gaugeLatticeConfigEquiv Λ U) (linkEquiv Λ e.link) e.dir =
        gaugeToPhys (e.eval U) := by
    intro e
    cases hd : e.dir with
    | true =>
      simp [orientedLink, OrientedLink.eval, hd, gaugeLatticeConfigEquiv_apply]
    | false =>
      simp only [orientedLink, OrientedLink.eval, hd, Bool.false_eq_true, ↓reduceIte,
        gaugeLatticeConfigEquiv_apply, Equiv.symm_apply_apply]
      rw [← SU2Haar.inv_def, gaugeToPhys_inv]
  unfold MathIR.YM.SU2PhysicalWilson.plaqHolonomy
    MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy
  change
    orientedLink (gaugeLatticeConfigEquiv Λ U) (linkEquiv Λ q.e1.link) q.e1.dir *
      orientedLink (gaugeLatticeConfigEquiv Λ U) (linkEquiv Λ q.e2.link) q.e2.dir *
      orientedLink (gaugeLatticeConfigEquiv Λ U) (linkEquiv Λ q.e3.link) q.e3.dir *
      orientedLink (gaugeLatticeConfigEquiv Λ U) (linkEquiv Λ q.e4.link) q.e4.dir =
    gaugeToPhys (q.e1.eval U * (q.e2.eval U * (q.e3.eval U * q.e4.eval U)))
  rw [hori q.e1, hori q.e2, hori q.e3, hori q.e4]
  simp only [gaugeToPhys_mul, mul_assoc]

/-- Exact Wilson action correspondence for any Trunk B `FiniteLattice` `Λ`. -/
theorem wilsonAction_gaugeLatticeToPhys (β : ℝ) (U : Λ.L → SU2Gauge) :
    MathIR.YM.SU2PhysicalWilson.wilsonAction β (gaugeLatticeToPhys Λ)
        (gaugeLatticeConfigEquiv Λ U) =
      β * MathIR.YM.SU2WilsonMeasureAndGauge.wilsonAction Λ.plaqs U := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonAction
    MathIR.YM.SU2WilsonMeasureAndGauge.wilsonAction
  congr 1
  rw [← Finset.sum_attach Λ.plaqs
    (fun q => MathIR.YM.SU2WilsonMeasureAndGauge.SU2.halfTr
      (MathIR.YM.SU2WilsonMeasureAndGauge.plaqHolonomy U q))]
  refine Fintype.sum_equiv (plaqEquiv Λ).symm _ _ fun p => ?_
  rw [plaqHolonomy_gaugeLatticeConfigEquiv Λ U p, halfTr_gaugeToPhys]

/-- Exact Boltzmann weight correspondence for any Trunk B `FiniteLattice` `Λ`. -/
theorem wilsonBoltzmann_gaugeLatticeToPhys (β : ℝ) (U : Λ.L → SU2Gauge) :
    MathIR.YM.SU2PhysicalWilson.wilsonBoltzmann β (gaugeLatticeToPhys Λ)
        (gaugeLatticeConfigEquiv Λ U) =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonWeight β Λ.plaqs U := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonBoltzmann
    MathIR.YM.SU2WilsonMeasureAndGauge.wilsonWeight
  rw [wilsonAction_gaugeLatticeToPhys Λ β U]

/-- Exact partition function equality for any Trunk B `FiniteLattice` `Λ`. -/
theorem wilsonZ_gaugeLatticeToPhys (β : ℝ) :
    MathIR.YM.SU2PhysicalWilson.wilsonZ β (gaugeLatticeToPhys Λ)
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (gaugeLatticeToPhys Λ).E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ
        (@SU2Haar.prodHaar Λ.L Λ.fintypeL) β Λ.plaqs := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonZ MathIR.YM.SU2WilsonMeasureAndGauge.wilsonZ
  rw [← (measurePreserving_gaugeLatticeConfigEquiv Λ).map_eq,
      (gaugeLatticeConfigEquiv Λ).measurableEmbedding.integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  exact wilsonBoltzmann_gaugeLatticeToPhys Λ β U

/-- Exact Wilson expectation transport for any Trunk B `FiniteLattice` `Λ`. -/
theorem wilsonExpect_gaugeLatticeToPhys (β : ℝ)
    (f : MathIR.YM.SU2PhysicalWilson.GaugeConfig (gaugeLatticeToPhys Λ).E → ℝ) :
    MathIR.YM.SU2PhysicalWilson.wilsonExpect β (gaugeLatticeToPhys Λ)
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (gaugeLatticeToPhys Λ).E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) f =
      MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect
        (@SU2Haar.prodHaar Λ.L Λ.fintypeL) β Λ.plaqs
        (fun U => f (gaugeLatticeConfigEquiv Λ U)) := by
  unfold MathIR.YM.SU2PhysicalWilson.wilsonExpect MathIR.YM.SU2WilsonMeasureAndGauge.wilsonExpect
  rw [wilsonZ_gaugeLatticeToPhys Λ β,
      ← (measurePreserving_gaugeLatticeConfigEquiv Λ).map_eq,
      (gaugeLatticeConfigEquiv Λ).measurableEmbedding.integral_map]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [wilsonBoltzmann_gaugeLatticeToPhys Λ β U]

/-- Exact normalized Wilson measure pushforward equality for any Trunk B `FiniteLattice` `Λ`. -/
theorem map_wilsonMeasure_gaugeLatticeToPhys (β : ℝ) :
    Measure.map (gaugeLatticeConfigEquiv Λ)
        (MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure
          (@SU2Haar.prodHaar Λ.L Λ.fintypeL) β Λ.plaqs) =
      MathIR.YM.SU2PhysicalWilson.wilsonMeasure β (gaugeLatticeToPhys Λ)
        (MathIR.YM.SU2PhysicalWilson.prodHaarMeasure (gaugeLatticeToPhys Λ).E
          MathIR.YM.SU2PhysicalWilson.canonicalHaarSU2) := by
  have he := (gaugeLatticeConfigEquiv Λ).measurableEmbedding
  have hmp := measurePreserving_gaugeLatticeConfigEquiv Λ
  ext s hs
  rw [Measure.map_apply he.measurable hs]
  unfold MathIR.YM.SU2WilsonMeasureAndGauge.wilsonMeasure
    MathIR.YM.SU2PhysicalWilson.wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [wilsonZ_gaugeLatticeToPhys Λ β]
  congr 1
  rw [withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
      ← hmp.map_eq,
      setLIntegral_map hs
        (MathIR.YM.SU2PhysicalWilson.continuous_wilsonBoltzmann β
          (gaugeLatticeToPhys Λ)).measurable.ennreal_ofReal
        he.measurable]
  refine setLIntegral_congr_fun (he.measurable hs) (fun U _ => ?_)
  rw [wilsonBoltzmann_gaugeLatticeToPhys Λ β U]

end ReverseTransport

end

end MathIR.YM.CanonicalSU2WilsonTrunkBridge

#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.su2MulEquiv
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.su2Homeomorph
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.su2MeasurableEquiv
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.map_su2Haar_eq_canonicalHaarSU2
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.map_canonicalHaarSU2_eq_su2Haar
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.measurePreserving_configToPhys
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonAction_configToPhys
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonBoltzmann_eq_wilsonWeight
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonZ_prodHaar_eq
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonExpect_prodHaar_eq
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.map_wilsonMeasure_prodHaar_eq
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.map_wilsonMeasure_prodHaar_symm_eq
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.integral_wilsonMeasure_prodHaar_eq
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonAction_gaugeLatticeToPhys
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonZ_gaugeLatticeToPhys
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.wilsonExpect_gaugeLatticeToPhys
#print axioms MathIR.YM.CanonicalSU2WilsonTrunkBridge.map_wilsonMeasure_gaugeLatticeToPhys
