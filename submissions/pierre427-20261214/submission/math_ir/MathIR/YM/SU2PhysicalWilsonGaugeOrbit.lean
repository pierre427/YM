import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import MathIR.YM.SU2PhysicalWilsonMeasure

/-!
# Measurable gauge orbits of finite Wilson configurations

The orbit identifies exactly those link configurations related by the local gauge
action. The quotient carries Mathlib's final measurable structure, so measurable
gauge-invariant observables descend without a choice of gauge representative.
-/

open MeasureTheory

namespace MathIR.YM.SU2PhysicalWilson

noncomputable section

/-- Each lattice specifies a local gauge group action through its endpoints. The action
is explicit because lattices with the same numbers of vertices and links can have different endpoints. -/
@[implicit_reducible]
def gaugeMulAction (L : FiniteLattice) : MulAction (GaugeTransform L.V) (GaugeConfig L.E) where
  smul := applyGauge L
  one_smul U := by
    change applyGauge L 1 U = U
    funext e
    simp [applyGauge]
  mul_smul g h U := by
    change applyGauge L (g * h) U = applyGauge L g (applyGauge L h U)
    funext e
    simp [applyGauge, mul_assoc]

/-- The orbit relation of the physical local gauge group on link configurations. -/
def gaugeOrbitRel (L : FiniteLattice) : Setoid (GaugeConfig L.E) :=
  @MulAction.orbitRel (GaugeTransform L.V) (GaugeConfig L.E) _ (gaugeMulAction L)

abbrev GaugeOrbit (L : FiniteLattice) := Quotient (gaugeOrbitRel L)

/-- The gauge orbit of a link configuration. -/
def gaugeOrbit (L : FiniteLattice) (U : GaugeConfig L.E) : GaugeOrbit L :=
  Quotient.mk _ U

theorem gaugeOrbit_eq_iff (L : FiniteLattice) (U W : GaugeConfig L.E) :
    gaugeOrbit L U = gaugeOrbit L W ↔ ∃ g : GaugeTransform L.V, applyGauge L g W = U :=
  Quotient.eq

@[simp]
theorem gaugeOrbit_applyGauge (L : FiniteLattice) (g : GaugeTransform L.V)
    (U : GaugeConfig L.E) : gaugeOrbit L (applyGauge L g U) = gaugeOrbit L U :=
  (gaugeOrbit_eq_iff L _ _).2 ⟨g, rfl⟩

theorem measurable_gaugeOrbit (L : FiniteLattice) : Measurable (gaugeOrbit L) :=
  measurable_quotient_mk''

/-- A gauge-invariant function descends to the space of physical gauge orbits. -/
def liftGaugeInvariant {α : Type*} (L : FiniteLattice) (F : GaugeConfig L.E → α)
    (hF : ∀ g U, F (applyGauge L g U) = F U) : GaugeOrbit L → α :=
  Quotient.lift F fun _ _ ⟨g, hg⟩ => hg ▸ hF g _

@[simp]
theorem liftGaugeInvariant_gaugeOrbit {α : Type*} (L : FiniteLattice) (F : GaugeConfig L.E → α)
    (hF : ∀ g U, F (applyGauge L g U) = F U) (U : GaugeConfig L.E) :
    liftGaugeInvariant L F hF (gaugeOrbit L U) = F U := rfl

theorem measurable_liftGaugeInvariant {α : Type*} [MeasurableSpace α] (L : FiniteLattice)
    (F : GaugeConfig L.E → α) (hF : ∀ g U, F (applyGauge L g U) = F U) (hFm : Measurable F) :
    Measurable (liftGaugeInvariant L F hF) :=
  measurable_from_quotient.2 hFm

/-- The normalized Wilson plaquette trace as a function of the physical gauge orbit. -/
def orbitPlaquetteHalfTrace (L : FiniteLattice) (p : Fin L.P) : GaugeOrbit L → ℝ :=
  liftGaugeInvariant L (fun U => halfTr (plaqHolonomy L U p))
    (fun g U => halfTr_plaqHolonomy_gauge_invariant L g U p)

@[simp]
theorem orbitPlaquetteHalfTrace_gaugeOrbit (L : FiniteLattice) (p : Fin L.P) (U : GaugeConfig L.E) :
    orbitPlaquetteHalfTrace L p (gaugeOrbit L U) = halfTr (plaqHolonomy L U p) := rfl

theorem measurable_orbitPlaquetteHalfTrace (L : FiniteLattice) (p : Fin L.P) :
    Measurable (orbitPlaquetteHalfTrace L p) :=
  measurable_liftGaugeInvariant _ _ _
    (continuous_halfTr.comp (continuous_plaqHolonomy L p)).measurable

end

end MathIR.YM.SU2PhysicalWilson

#print axioms MathIR.YM.SU2PhysicalWilson.gaugeOrbit_eq_iff
#print axioms MathIR.YM.SU2PhysicalWilson.measurable_liftGaugeInvariant
