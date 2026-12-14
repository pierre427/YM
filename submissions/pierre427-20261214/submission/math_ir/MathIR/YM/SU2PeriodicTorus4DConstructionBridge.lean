/-
  MathIR/YM/SU2PeriodicTorus4DConstructionBridge.lean
  ---------------------------------------------------
  Concrete Construction of the 4D Periodic Hypercubic Torus `FiniteLattice` of Size
  `L₀ × L₁ × L₂ × L₃` (`V = L₀ L₁ L₂ L₃`, `E = 4 V`, `P = 6 V`), Explicit `V - 1`-Edge
  Lexicographic Spanning Tree `RootedForest`, Exact 4-Axis Cyclic-Shift Invariance of the
  Physical `SU(2)` Wilson Measure, and Unconditional Instantiation of the Gauge-Fixed
  Weak-Coupling Free-Energy & Chessboard `κ(β)` Discharge (`leanprover/lean4:v4.32.0`,
  Mathlib-backed, zero `sorryAx`, zero warnings, standard axioms only).

  Addresses Priorities A, B, C, and D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md`
  (Categories C & D):
  - Discharges the abstract lattice, edge/plaquette count (`E = 4 V, P = 6 V`), and
    abstract `RootedForest` spanning-tree (`card = V - 1`) hypotheses of
    `SU2GaugeFixedFreeEnergyAndChessboardBridge` by explicitly constructing the concrete
    4D periodic hypercubic torus `periodicTorus4D L₀ L₁ L₂ L₃` and its explicit
    lexicographic spanning tree `torusSpanningTree`.
  - Proves exact 4-axis cyclic-shift invariance of `wilsonAction`, `wilsonBoltzmann`,
    `prodHaarMeasure`, `wilsonExpect`, and `wilsonMeasure` on `periodicTorus4D`.
  - Instantiates `neg_log_smallFieldZ_4d_gaugeFixed_per_site`,
    `chessboard_weak_coupling_kappa_discharged_uniform`, and `elitzur_canonical_wilsonMeasure_zero`
    unconditionally on every concrete 4D periodic torus `L₀ × L₁ × L₂ × L₃` (`2 ≤ L_μ`).

  What this module establishes (proved in Lean 4.32.0 + Mathlib):
  1. **Concrete 4D Periodic Hypercubic Torus `periodicTorus4D L₀ L₁ L₂ L₃` (`2 ≤ L_μ`):**
     - Vertex type `TorusVert L₀ L₁ L₂ L₃ := Fin L₀ × Fin L₁ × Fin L₂ × Fin L₃` with explicit
       equivalence `torusVertEquiv : TorusVert L₀ L₁ L₂ L₃ ≃ Fin (L₀ * L₁ * L₂ * L₃)`.
     - Edge type `TorusEdge L₀ L₁ L₂ L₃ := TorusVert L₀ L₁ L₂ L₃ × Fin 4` with explicit
       equivalence `torusEdgeEquiv : TorusEdge L₀ L₁ L₂ L₃ ≃ Fin (4 * (L₀ * L₁ * L₂ * L₃))`,
       where `(x, μ)` runs from `x` to `shiftAxis x μ`.
     - Plaquette type `TorusPlaq L₀ L₁ L₂ L₃ := TorusVert L₀ L₁ L₂ L₃ × Fin 6` with explicit
       equivalence `torusPlaqEquiv : TorusPlaq L₀ L₁ L₂ L₃ ≃ Fin (6 * (L₀ * L₁ * L₂ * L₃))`,
       mapping `Fin 6` to the 6 oriented coordinate planes `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)`
       and proving `plaqClosed` unconditionally.
     - `periodicTorus4D_V`, `periodicTorus4D_E`, `periodicTorus4D_P`, and
       `periodicTorus4D_src_ne_dst` (no self-loops when `2 ≤ L_μ`).
  2. **Explicit `V - 1`-Edge Lexicographic Spanning Tree `torusSpanningTree`:**
     - `isTreeEdge : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → Bool` and `isTreeFin`.
     - `torusSpanningTree : RootedForest (periodicTorus4D ...) (isTreeFin ...)`: constructive
       rooted spanning tree rooted at `(0, 0, 0, 0)` with depth `x₀ + x₁ + x₂ + x₃`.
     - `torusSpanningTree_card`: `(Finset.univ.filter (isTreeFin ...)).card = L₀ * L₁ * L₂ * L₃ - 1`.
     - `torusSpanningTree_nonTree_card`:
       `(Finset.univ.filter (fun e => ¬ isTreeFin ... e)).card = 3 * (L₀ * L₁ * L₂ * L₃) + 1`.
  3. **Exact 4-Axis Cyclic-Shift Invariance of the Physical `SU(2)` Wilson Measure:**
     - `shiftVert μ`, `shiftEdge μ`, `shiftPlaq μ` equivalences for every axis `μ : Fin 4`.
     - `plaqHolonomy_comp_shiftEdge`, `wilsonAction_comp_shiftEdge`, and
       `wilsonBoltzmann_comp_shiftEdge`.
     - `measurePreserving_prodHaar_shiftEdge`: exact preservation of `prodHaarMeasure`.
     - `measurePreserving_wilsonMeasure_shiftEdge` and `wilsonExpect_comp_shiftEdge`: exact
       4-axis translation invariance of the physical finite-volume `SU(2)` Wilson probability measure.
  4. **Unconditional Instantiation on `periodicTorus4D`:**
     - `periodicTorus4D_neg_log_smallFieldZ_gaugeFixed_per_site`:
       `-(1 / V) * log (smallFieldZ β L ...) ≤ kappaGaugeFixed4D V β` with zero abstract
       lattice or spanning-tree hypotheses.
     - `periodicTorus4D_gaugeFixed_free_energy_and_kappa_discharged`: volume-uniform
       weak-coupling threshold `β₀(ε) ≥ 1` simultaneously discharging the free-energy bound and
       strictly positive chessboard defect exponent `0 < (1/2) β ε * 6 ≤ β ε * 6 - κ_gf(V, β)`
       on every concrete 4D periodic torus `L₀ × L₁ × L₂ × L₃` (`2 ≤ L_μ`).
     - `periodicTorus4D_elitzur_zero`: Elitzur's theorem unconditionally on every link of
       `periodicTorus4D` under `canonicalHaarSU2`.

  `what_it_does_not_establish`:
  - Does NOT prove `HasWeylSemicircleLaw canonicalHaarSU2` inside this module; the
    free-energy / chessboard theorems take a bi-invariant probability measure `μH` satisfying
    `HasWeylSemicircleLaw μH` as an explicit hypothesis (tracked separately in
    `SU2HaarWeylPushforwardBridge` / `SU2HopfHaarWeylFormulaBridge`).
  - Does NOT construct the 4D reflection-positivity chessboard inequality itself on
    `periodicTorus4D` (the chessboard inequality on a periodic torus requires even side lengths
    and hyperplane-reflection factorization, tracked separately).
  - Does NOT establish the infinite-volume limit (`L_μ → ∞`), continuum limit (`a ↓ 0`),
    or the 4D `SU(2)` Yang–Mills mass gap (`scope: "exploratory_research"`).
-/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathIR.YM.SU2PhysicalWilsonMeasure
import MathIR.YM.SU2MaximalTreeAndExact2DWilsonBridge
import MathIR.YM.SU2GaugeFixedFreeEnergyAndChessboardBridge

set_option maxHeartbeats 400000

open scoped BigOperators ENNReal
open MeasureTheory Set
open MathIR.YM.SU2PhysicalWilson
open MathIR.YM.SU2WilsonFreeEnergy
open MathIR.YM.SU2MaximalTreeAndExact2DWilson
open MathIR.YM.SU2GaugeFixedFreeEnergy

namespace MathIR.YM.SU2PeriodicTorus4D

noncomputable section

-- ============================================================================
-- Section 1: Concrete 4D Periodic Hypercubic Torus `periodicTorus4D`
-- ============================================================================

/-- Vertex type of the 4D periodic hypercubic torus `ℤ/L₀ℤ × ℤ/L₁ℤ × ℤ/L₂ℤ × ℤ/L₃ℤ`. -/
abbrev TorusVert (L₀ L₁ L₂ L₃ : ℕ) := Fin L₀ × Fin L₁ × Fin L₂ × Fin L₃

/-- Directed link type `(x, μ)` on the 4D periodic hypercubic torus. -/
abbrev TorusEdge (L₀ L₁ L₂ L₃ : ℕ) := TorusVert L₀ L₁ L₂ L₃ × Fin 4

/-- Oriented plaquette type `(x, π)` on the 4D periodic hypercubic torus (`Fin 6` planes). -/
abbrev TorusPlaq (L₀ L₁ L₂ L₃ : ℕ) := TorusVert L₀ L₁ L₂ L₃ × Fin 6

/-- Explicit bijection `TorusVert L₀ L₁ L₂ L₃ ≃ Fin (L₀ * L₁ * L₂ * L₃)`. -/
def torusVertEquiv (L₀ L₁ L₂ L₃ : ℕ) :
    TorusVert L₀ L₁ L₂ L₃ ≃ Fin (L₀ * L₁ * L₂ * L₃) :=
  ((Equiv.prodCongrRight fun _ =>
      (Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv).trans
    finProdFinEquiv).trans (finCongr (by ring))

/-- Explicit bijection `TorusEdge L₀ L₁ L₂ L₃ ≃ Fin (4 * (L₀ * L₁ * L₂ * L₃))`. -/
def torusEdgeEquiv (L₀ L₁ L₂ L₃ : ℕ) :
    TorusEdge L₀ L₁ L₂ L₃ ≃ Fin (4 * (L₀ * L₁ * L₂ * L₃)) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongrRight fun _ => torusVertEquiv L₀ L₁ L₂ L₃).trans finProdFinEquiv)

/-- Explicit bijection `TorusPlaq L₀ L₁ L₂ L₃ ≃ Fin (6 * (L₀ * L₁ * L₂ * L₃))`. -/
def torusPlaqEquiv (L₀ L₁ L₂ L₃ : ℕ) :
    TorusPlaq L₀ L₁ L₂ L₃ ≃ Fin (6 * (L₀ * L₁ * L₂ * L₃)) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongrRight fun _ => torusVertEquiv L₀ L₁ L₂ L₃).trans finProdFinEquiv)

/-- Cyclic increment `i ↦ (i + 1) mod n` on `Fin n`. -/
def incFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- Cyclic decrement `i ↦ (i + n - 1) mod n` on `Fin n`. -/
def decFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma incFin_decFin {n : ℕ} (i : Fin n) : incFin (decFin i) = i := by
  ext
  simp only [incFin, decFin]
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  by_cases hi : i.val = 0
  · have h1 : (0 + n - 1) % n = n - 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (n - 1 + 1) % n = 0 := by
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    rw [hi, h1, h2]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (i.val - 1 + 1) % n = i.val := by
      have : i.val - 1 + 1 = i.val := by omega
      rw [this, Nat.mod_eq_of_lt i.isLt]
    rw [h1, h2]

lemma decFin_incFin {n : ℕ} (i : Fin n) : decFin (incFin i) = i := by
  ext
  simp only [incFin, decFin]
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi]
    have h1 : i.val + 1 + n - 1 = i.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have h1 : 0 + n - 1 = i.val := by omega
    rw [h1, Nat.mod_eq_of_lt i.isLt]

lemma incFin_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : incFin i ≠ i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [incFin] at hval
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hval
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval
    omega

/-- Forward unit cyclic shift along axis `μ : Fin 4` on `TorusVert`. -/
def shiftAxis {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) :
    Fin 4 → TorusVert L₀ L₁ L₂ L₃
  | ⟨0, _⟩ => (incFin x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, incFin x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, incFin x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, incFin x.2.2.2)

/-- Backward unit cyclic shift along axis `μ : Fin 4` on `TorusVert`. -/
def shiftAxisInv {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) :
    Fin 4 → TorusVert L₀ L₁ L₂ L₃
  | ⟨0, _⟩ => (decFin x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, decFin x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, decFin x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, decFin x.2.2.2)

lemma shiftAxis_comm {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) (μ ν : Fin 4) :
    shiftAxis (shiftAxis x μ) ν = shiftAxis (shiftAxis x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma shiftAxis_shiftAxisInv {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) (μ : Fin 4) :
    shiftAxis (shiftAxisInv x μ) μ = x := by
  fin_cases μ <;> simp [shiftAxis, shiftAxisInv, incFin_decFin]

lemma shiftAxisInv_shiftAxis {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) (μ : Fin 4) :
    shiftAxisInv (shiftAxis x μ) μ = x := by
  fin_cases μ <;> simp [shiftAxis, shiftAxisInv, decFin_incFin]

lemma shiftAxis_ne_self {L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (x : TorusVert L₀ L₁ L₂ L₃) (μ : Fin 4) :
    shiftAxis x μ ≠ x := by
  fin_cases μ
  · intro h; exact incFin_ne_self h₀ x.1 (congrArg Prod.fst h)
  · intro h; exact incFin_ne_self h₁ x.2.1 (congrArg (fun v => v.2.1) h)
  · intro h; exact incFin_ne_self h₂ x.2.2.1 (congrArg (fun v => v.2.2.1) h)
  · intro h; exact incFin_ne_self h₃ x.2.2.2 (congrArg (fun v => v.2.2.2) h)

/-- The 6 oriented coordinate planes `(μ, ν)` (`0 ≤ μ < ν ≤ 3`) of a 4D hypercubic lattice. -/
def plaqAxes : Fin 6 → Fin 4 × Fin 4
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 3)
  | ⟨3, _⟩ => (1, 2)
  | ⟨4, _⟩ => (1, 3)
  | ⟨5, _⟩ => (2, 3)

/-- The 4 boundary edges of plaquette `(x, π)` in cyclic order. -/
def torusPlaqEdge {L₀ L₁ L₂ L₃ : ℕ} (p : TorusPlaq L₀ L₁ L₂ L₃) :
    Fin 4 → TorusEdge L₀ L₁ L₂ L₃
  | ⟨0, _⟩ => (p.1, (plaqAxes p.2).1)
  | ⟨1, _⟩ => (shiftAxis p.1 (plaqAxes p.2).1, (plaqAxes p.2).2)
  | ⟨2, _⟩ => (shiftAxis p.1 (plaqAxes p.2).2, (plaqAxes p.2).1)
  | ⟨3, _⟩ => (p.1, (plaqAxes p.2).2)

/-- The 4 boundary orientations `(true, true, false, false)` of every plaquette. -/
def torusPlaqSign : Fin 4 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false

/-- **Concrete 4D Periodic Hypercubic Torus `FiniteLattice` of Size `L₀ × L₁ × L₂ × L₃`:**
    Has `V = L₀ * L₁ * L₂ * L₃` vertices, `E = 4 * V` directed links, and `P = 6 * V`
    closed 4-link plaquettes. -/
def periodicTorus4D (L₀ L₁ L₂ L₃ : ℕ)
    (_h₀ : 2 ≤ L₀) (_h₁ : 2 ≤ L₁) (_h₂ : 2 ≤ L₂) (_h₃ : 2 ≤ L₃) : FiniteLattice where
  V := L₀ * L₁ * L₂ * L₃
  E := 4 * (L₀ * L₁ * L₂ * L₃)
  P := 6 * (L₀ * L₁ * L₂ * L₃)
  src e := torusVertEquiv L₀ L₁ L₂ L₃ (torusEdgeEquiv L₀ L₁ L₂ L₃ |>.symm e).1
  dst e :=
    let em := (torusEdgeEquiv L₀ L₁ L₂ L₃).symm e
    torusVertEquiv L₀ L₁ L₂ L₃ (shiftAxis em.1 em.2)
  plaqEdges p k :=
    torusEdgeEquiv L₀ L₁ L₂ L₃ (torusPlaqEdge ((torusPlaqEquiv L₀ L₁ L₂ L₃).symm p) k)
  plaqSigns _ k := torusPlaqSign k
  plaqClosed p := by
    set q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
    simp only [torusPlaqSign, ↓reduceIte, Bool.false_eq_true, Equiv.symm_apply_apply,
      torusPlaqEdge, true_and, and_true]
    exact congrArg (torusVertEquiv L₀ L₁ L₂ L₃)
      (shiftAxis_comm q.1 (plaqAxes q.2).1 (plaqAxes q.2).2)

@[simp] lemma periodicTorus4D_V (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).V = L₀ * L₁ * L₂ * L₃ := rfl

@[simp] lemma periodicTorus4D_E (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E = 4 * (L₀ * L₁ * L₂ * L₃) := rfl

@[simp] lemma periodicTorus4D_P (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).P = 6 * (L₀ * L₁ * L₂ * L₃) := rfl

lemma torusVolume_pos {L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    1 ≤ L₀ * L₁ * L₂ * L₃ := by
  have h0 : 0 < L₀ := by omega
  have h1 : 0 < L₁ := by omega
  have h2 : 0 < L₂ := by omega
  have h3 : 0 < L₃ := by omega
  have hpos : 0 < L₀ * L₁ * L₂ * L₃ := by positivity
  omega

/-- Every link of `periodicTorus4D` (`2 ≤ L_μ`) has distinct endpoints (no self-loops). -/
theorem periodicTorus4D_src_ne_dst (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).src e ≠
      (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).dst e := by
  intro h
  simp only [periodicTorus4D] at h
  have hveq := (torusVertEquiv L₀ L₁ L₂ L₃).injective h
  exact shiftAxis_ne_self h₀ h₁ h₂ h₃ _ _ hveq.symm

section DiagonalMetricSource

variable {L₀ L₁ L₂ L₃ : ℕ}
variable (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)

local notation "Λ" => periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃

/-- For a diagonal Euclidean metric with entries `exp (2 * s i)`, this is
    the logarithm of the volume times the two inverse metric entries of a plane. -/
def diagonalMetricPlaneLogWeight (s : Fin 4 → ℝ) (plane : Fin 6) : ℝ :=
  (∑ i, s i) - 2 * s (plaqAxes plane).1 - 2 * s (plaqAxes plane).2

@[simp] theorem diagonalMetricPlaneLogWeight_add_const (s : Fin 4 → ℝ) (c : ℝ)
    (plane : Fin 6) :
    diagonalMetricPlaneLogWeight (fun i => s i + c) plane =
      diagonalMetricPlaneLogWeight s plane := by
  simp [diagonalMetricPlaneLogWeight, Finset.sum_add_distrib]
  ring

private theorem diagonalMetricPlaneLogWeight_mul (t : ℝ) (s : Fin 4 → ℝ)
    (plane : Fin 6) :
    diagonalMetricPlaneLogWeight (fun i => t * s i) plane =
      t * diagonalMetricPlaneLogWeight s plane := by
  simp only [diagonalMetricPlaneLogWeight, ← Finset.mul_sum]
  ring

/-- Wilson plaquette coefficients for a prescribed diagonal metric source,
    sampled at the base vertex of each oriented plaquette. -/
def torusDiagonalMetricPlaquetteWeights (β : ℝ)
    (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) : ℝ :=
  let q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
  β * Real.exp (diagonalMetricPlaneLogWeight (s q.1) q.2)

/-- Finite Wilson partition function with this bare metric source on the fixed
    periodic torus and its canonical product Haar measure. -/
def torusDiagonalMetricZ (β : ℝ) (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) : ℝ :=
  plaquetteSourceZ Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)
    (torusDiagonalMetricPlaquetteWeights β s)

@[simp] theorem torusDiagonalMetricZ_flat (β : ℝ) :
    torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun _ _ => 0) =
      wilsonZ β Λ (prodHaarMeasure (Λ).E canonicalHaarSU2) := by
  unfold torusDiagonalMetricZ
  have hw : torusDiagonalMetricPlaquetteWeights (L₀ := L₀) (L₁ := L₁)
      (L₂ := L₂) (L₃ := L₃) β (fun _ _ => 0) = fun _ => β := by
    funext p
    simp [torusDiagonalMetricPlaquetteWeights, diagonalMetricPlaneLogWeight]
  rw [hw]
  exact plaquetteSourceZ_const β Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)

/-- Pointwise Weyl rescaling of the bare vertex metric leaves this finite
    partition function fixed. The number of links and Haar measure are fixed. -/
theorem torusDiagonalMetricZ_weyl (β : ℝ) (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ)
    (c : TorusVert L₀ L₁ L₂ L₃ → ℝ) :
    torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun x i => s x i + c x) =
      torusDiagonalMetricZ h₀ h₁ h₂ h₃ β s := by
  unfold torusDiagonalMetricZ
  congr 1
  funext p
  simp [torusDiagonalMetricPlaquetteWeights]

/-- The actual finite logarithmic partition response in the bare Weyl
    direction is zero for this metric coupling at fixed bare `β`. -/
theorem torusDiagonalMetricLogZ_weyl_hasDerivAt (β t : ℝ)
    (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) (c : TorusVert L₀ L₁ L₂ L₃ → ℝ) :
    HasDerivAt
      (fun u => Real.log (torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun x i => s x i + u * c x)))
      0 t := by
  simpa only [torusDiagonalMetricZ_weyl] using
    hasDerivAt_const t (Real.log (torusDiagonalMetricZ h₀ h₁ h₂ h₃ β s))

/-- The infinitesimal bare plaquette coefficient for a diagonal log-length
    variation from the flat metric. -/
def torusDiagonalMetricDirection (β : ℝ)
    (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) : ℝ :=
  let q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
  β * diagonalMetricPlaneLogWeight (s q.1) q.2

/-- The flat metric coefficient derivative is the coefficient used in the
    linearized diagonal metric source. -/
theorem torusDiagonalMetricPlaquetteWeights_hasDerivAt_zero (β : ℝ)
    (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) :
    HasDerivAt (fun t => torusDiagonalMetricPlaquetteWeights β (fun x i => t * s x i) p)
      (torusDiagonalMetricDirection β s p) 0 := by
  let q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
  let a := diagonalMetricPlaneLogWeight (s q.1) q.2
  change HasDerivAt
    (fun t => β * Real.exp (diagonalMetricPlaneLogWeight (fun i => t * s q.1 i) q.2))
    (β * a) 0
  simp_rw [diagonalMetricPlaneLogWeight_mul]
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const a).exp).const_mul β

/-- For the affine plaquette-coupling path with the same flat-metric tangent,
    the normalized finite Wilson log-partition derivative is the expected
    plaquette score in the canonical, unperturbed Wilson law. -/
theorem torusDiagonalMetricLinearizedLogZ_hasDerivAt_zero (β : ℝ)
    (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) :
    HasDerivAt (fun t => Real.log
      (plaquetteSourceZ Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)
        (fun p => β + t * torusDiagonalMetricDirection β s p) /
          torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun _ _ => 0)))
      (wilsonExpect β Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)
        (plaquetteSource Λ (torusDiagonalMetricDirection β s))) 0 := by
  rw [torusDiagonalMetricZ_flat]
  exact wilson_logPlaquetteSourceZ_hasDerivAt_zero β Λ
    (prodHaarMeasure (Λ).E canonicalHaarSU2) (torusDiagonalMetricDirection β s)

/-- The log-partition response of the actual nonlinear diagonal metric
    path at the flat metric, divided by the flat partition function. -/
theorem torusDiagonalMetricLogZ_hasDerivAt_zero (β : ℝ)
    (s : TorusVert L₀ L₁ L₂ L₃ → Fin 4 → ℝ) :
    HasDerivAt
      (fun t => Real.log
        (torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun x i => t * s x i) /
          torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun _ _ => 0)))
      (wilsonExpect β Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)
        (plaquetteSource Λ (torusDiagonalMetricDirection β s))) 0 := by
  let a (p : Fin (Λ).P) : ℝ :=
    let q := (torusPlaqEquiv L₀ L₁ L₂ L₃).symm p
    diagonalMetricPlaneLogWeight (s q.1) q.2
  let w (t : ℝ) (p : Fin (Λ).P) := β * Real.exp (t * a p)
  let w' (t : ℝ) (p : Fin (Λ).P) := β * Real.exp (t * a p) * a p
  let B (p : Fin (Λ).P) := |β| * Real.exp |a p|
  have hd : HasDerivAt
      (fun t => Real.log
        (plaquetteSourceZ Λ (prodHaarMeasure (Λ).E canonicalHaarSU2) (w t) /
          wilsonZ β Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)))
      (wilsonExpect β Λ (prodHaarMeasure (Λ).E canonicalHaarSU2)
        (plaquetteSource Λ (w' 0))) 0 := by
    apply wilson_logPlaquetteSourceZ_hasDerivAt_zero_of_path β Λ _ w w' B
      (fun p => B p * |a p|)
    · funext p
      simp [w]
    · intro t ht p
      have ht' : |t| ≤ 1 := (show |t| < 1 by simpa [Metric.mem_ball, Real.dist_eq] using ht).le
      have he : Real.exp (t * a p) ≤ Real.exp |a p| := by
        apply Real.exp_le_exp.mpr
        calc
          t * a p ≤ |t * a p| := le_abs_self _
          _ = |t| * |a p| := abs_mul _ _
          _ ≤ 1 * |a p| := mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
          _ = |a p| := one_mul _
      have hw : |w t p| ≤ B p := by
        simp only [w, B, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
      exact ⟨hw, by
        change |w t p * a p| ≤ _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)⟩
    · intro t _ p
      simpa [w, w', mul_assoc] using (((hasDerivAt_id t).mul_const (a p)).exp).const_mul β
  have hw (t : ℝ) :
      torusDiagonalMetricZ h₀ h₁ h₂ h₃ β (fun x i => t * s x i) =
        plaquetteSourceZ Λ (prodHaarMeasure (Λ).E canonicalHaarSU2) (w t) := by
    unfold torusDiagonalMetricZ
    congr 1
    funext p
    simp [torusDiagonalMetricPlaquetteWeights, w, a, diagonalMetricPlaneLogWeight_mul]
  have hw' : w' 0 = torusDiagonalMetricDirection β s := by
    funext p
    simp [w', a, torusDiagonalMetricDirection]
  rw [hw'] at hd
  simpa only [hw, torusDiagonalMetricZ_flat] using hd

end DiagonalMetricSource

-- ============================================================================
-- Section 2: Explicit Lexicographic Spanning Tree `torusSpanningTree` (`V - 1` Edges)
-- ============================================================================

/-- Root vertex `(0, 0, 0, 0)` of the lexicographic spanning tree on `periodicTorus4D`. -/
def rootVert (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    TorusVert L₀ L₁ L₂ L₃ :=
  (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Manhattan depth `x₀ + x₁ + x₂ + x₃` from the root `(0, 0, 0, 0)`. -/
def vertDepth {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) : ℕ :=
  x.1.val + x.2.1.val + x.2.2.1.val + x.2.2.2.val

/-- Lexicographic spanning-tree edge predicate on `TorusEdge L₀ L₁ L₂ L₃`:
    an edge `(x, μ)` belongs to the spanning tree iff `x_μ + 1 < L_μ` (no periodic wrap)
    and all coordinates strictly after `μ` vanish. -/
def isTreeEdge {L₀ L₁ L₂ L₃ : ℕ} (x : TorusVert L₀ L₁ L₂ L₃) : Fin 4 → Bool
  | ⟨0, _⟩ => decide (x.1.val + 1 < L₀ ∧ x.2.1.val = 0 ∧ x.2.2.1.val = 0 ∧ x.2.2.2.val = 0)
  | ⟨1, _⟩ => decide (x.2.1.val + 1 < L₁ ∧ x.2.2.1.val = 0 ∧ x.2.2.2.val = 0)
  | ⟨2, _⟩ => decide (x.2.2.1.val + 1 < L₂ ∧ x.2.2.2.val = 0)
  | ⟨3, _⟩ => decide (x.2.2.2.val + 1 < L₃)

/-- Spanning-tree predicate on `Fin (4 * (L₀ * L₁ * L₂ * L₃))`. -/
def isTreeFin (L₀ L₁ L₂ L₃ : ℕ) (e : Fin (4 * (L₀ * L₁ * L₂ * L₃))) : Prop :=
  let em := (torusEdgeEquiv L₀ L₁ L₂ L₃).symm e
  isTreeEdge em.1 em.2 = true

instance decidablePred_isTreeFin (L₀ L₁ L₂ L₃ : ℕ) :
    DecidablePred (isTreeFin L₀ L₁ L₂ L₃) := fun e => by
  unfold isTreeFin
  infer_instance

/-- Every lexicographic tree edge strictly increases `vertDepth` by `1`. -/
lemma vertDepth_shiftAxis_of_isTreeEdge {L₀ L₁ L₂ L₃ : ℕ}
    {x : TorusVert L₀ L₁ L₂ L₃} {μ : Fin 4} (h : isTreeEdge x μ = true) :
    vertDepth (shiftAxis x μ) = vertDepth x + 1 := by
  fin_cases μ <;>
    simp only [isTreeEdge, decide_eq_true_eq, shiftAxis, vertDepth, incFin] at h ⊢
  · rw [Nat.mod_eq_of_lt h.1]; omega
  · rw [Nat.mod_eq_of_lt h.1]; omega
  · rw [Nat.mod_eq_of_lt h.1]; omega
  · rw [Nat.mod_eq_of_lt h]; omega

/-- Explicit incoming tree edge for any vertex `y : TorusVert L₀ L₁ L₂ L₃`:
    decrements the last nonzero coordinate of `y`, or returns `none` at `(0, 0, 0, 0)`. -/
def parentTreeEdge {L₀ L₁ L₂ L₃ : ℕ} (y : TorusVert L₀ L₁ L₂ L₃) :
    Option { em : TorusEdge L₀ L₁ L₂ L₃ // isTreeEdge em.1 em.2 = true } :=
  if h3 : 0 < y.2.2.2.val then
    some ⟨((y.1, y.2.1, y.2.2.1, ⟨y.2.2.2.val - 1, by omega⟩), 3), by
      simp only [isTreeEdge, decide_eq_true_eq]; omega⟩
  else if h2 : 0 < y.2.2.1.val then
    some ⟨((y.1, y.2.1, ⟨y.2.2.1.val - 1, by omega⟩, y.2.2.2), 2), by
      simp only [isTreeEdge, decide_eq_true_eq]; omega⟩
  else if h1 : 0 < y.2.1.val then
    some ⟨((y.1, ⟨y.2.1.val - 1, by omega⟩, y.2.2.1, y.2.2.2), 1), by
      simp only [isTreeEdge, decide_eq_true_eq]; omega⟩
  else if h0 : 0 < y.1.val then
    some ⟨((⟨y.1.val - 1, by omega⟩, y.2.1, y.2.2.1, y.2.2.2), 0), by
      simp only [isTreeEdge, decide_eq_true_eq]; omega⟩
  else
    none

lemma parentTreeEdge_spec {L₀ L₁ L₂ L₃ : ℕ} (y : TorusVert L₀ L₁ L₂ L₃)
    (em : { em : TorusEdge L₀ L₁ L₂ L₃ // isTreeEdge em.1 em.2 = true }) :
    parentTreeEdge y = some em ↔ shiftAxis em.1.1 em.1.2 = y := by
  constructor
  · intro h
    unfold parentTreeEdge at h
    split_ifs at h with h3 h2 h1 h0
    · injection h with heq
      have h1' : em.1 = ((y.1, y.2.1, y.2.2.1, ⟨y.2.2.2.val - 1, by omega⟩), 3) :=
        congrArg Subtype.val heq.symm
      rw [h1']
      simp only [shiftAxis, incFin]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      ext
      dsimp only
      have : y.2.2.2.val - 1 + 1 = y.2.2.2.val := by omega
      rw [this, Nat.mod_eq_of_lt y.2.2.2.isLt]
    · injection h with heq
      have h1' : em.1 = ((y.1, y.2.1, ⟨y.2.2.1.val - 1, by omega⟩, y.2.2.2), 2) :=
        congrArg Subtype.val heq.symm
      rw [h1']
      simp only [shiftAxis, incFin]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      ext
      dsimp only
      have : y.2.2.1.val - 1 + 1 = y.2.2.1.val := by omega
      rw [this, Nat.mod_eq_of_lt y.2.2.1.isLt]
    · injection h with heq
      have h1' : em.1 = ((y.1, ⟨y.2.1.val - 1, by omega⟩, y.2.2.1, y.2.2.2), 1) :=
        congrArg Subtype.val heq.symm
      rw [h1']
      simp only [shiftAxis, incFin]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext
      dsimp only
      have : y.2.1.val - 1 + 1 = y.2.1.val := by omega
      rw [this, Nat.mod_eq_of_lt y.2.1.isLt]
    · injection h with heq
      have h1' : em.1 = ((⟨y.1.val - 1, by omega⟩, y.2.1, y.2.2.1, y.2.2.2), 0) :=
        congrArg Subtype.val heq.symm
      rw [h1']
      simp only [shiftAxis, incFin]
      refine Prod.ext ?_ rfl
      ext
      dsimp only
      have : y.1.val - 1 + 1 = y.1.val := by omega
      rw [this, Nat.mod_eq_of_lt y.1.isLt]
  · intro hdst
    subst hdst
    rcases em with ⟨⟨x, μ⟩, htree⟩
    fin_cases μ
    · simp only [isTreeEdge, decide_eq_true_eq] at htree
      rcases htree with ⟨hlt, hx1, hx2, hx3⟩
      unfold parentTreeEdge
      have hinc : (incFin x.1).val = x.1.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [shiftAxis, hx3, hx2, hx1, hinc, lt_self_iff_false, ↓reduceDIte,
        Nat.succ_pos', Option.some.injEq]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      refine Prod.ext ?_ rfl
      ext
      simp
    · simp only [isTreeEdge, decide_eq_true_eq] at htree
      rcases htree with ⟨hlt, hx2, hx3⟩
      unfold parentTreeEdge
      have hinc : (incFin x.2.1).val = x.2.1.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [shiftAxis, hx3, hx2, hinc, lt_self_iff_false, ↓reduceDIte,
        Nat.succ_pos', Option.some.injEq]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      ext
      simp
    · simp only [isTreeEdge, decide_eq_true_eq] at htree
      rcases htree with ⟨hlt, hx3⟩
      unfold parentTreeEdge
      have hinc : (incFin x.2.2.1).val = x.2.2.1.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [shiftAxis, hx3, hinc, lt_self_iff_false, ↓reduceDIte,
        Nat.succ_pos', Option.some.injEq]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      ext
      simp
    · simp only [isTreeEdge, decide_eq_true_eq] at htree
      unfold parentTreeEdge
      have hinc : (incFin x.2.2.2).val = x.2.2.2.val + 1 := Nat.mod_eq_of_lt htree
      simp only [shiftAxis, hinc, Nat.succ_pos', ↓reduceDIte, Option.some.injEq]
      apply Subtype.ext
      refine Prod.ext ?_ rfl
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
      ext
      simp

lemma parentTreeEdge_eq_none_iff {L₀ L₁ L₂ L₃ : ℕ}
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (y : TorusVert L₀ L₁ L₂ L₃) :
    parentTreeEdge y = none ↔ y = rootVert L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ := by
  unfold parentTreeEdge rootVert
  split_ifs with h3 h2 h1 h0
  · constructor
    · intro h; cases h
    · intro hy; rw [hy] at h3; simp at h3
  · constructor
    · intro h; cases h
    · intro hy; rw [hy] at h2; simp at h2
  · constructor
    · intro h; cases h
    · intro hy; rw [hy] at h1; simp at h1
  · constructor
    · intro h; cases h
    · intro hy; rw [hy] at h0; simp at h0
  · constructor
    · intro _
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext; dsimp; omega)
    · intro _; rfl

/-- **Constructive Lexicographic Spanning Tree `RootedForest` on `periodicTorus4D`:**
    Rooted at `(0, 0, 0, 0)` with Manhattan depth `x₀ + x₁ + x₂ + x₃` and unique incoming
    tree edge `parentTreeEdge`. -/
def torusSpanningTree (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    RootedForest (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) (isTreeFin L₀ L₁ L₂ L₃) where
  depth v := vertDepth ((torusVertEquiv L₀ L₁ L₂ L₃).symm v)
  parentEdge v :=
    (parentTreeEdge ((torusVertEquiv L₀ L₁ L₂ L₃).symm v)).map fun em =>
      ⟨torusEdgeEquiv L₀ L₁ L₂ L₃ em.1, by
        simpa [isTreeFin] using em.2⟩
  parentEdge_spec v e := by
    let y := (torusVertEquiv L₀ L₁ L₂ L₃).symm v
    let em : { em : TorusEdge L₀ L₁ L₂ L₃ // isTreeEdge em.1 em.2 = true } :=
      ⟨(torusEdgeEquiv L₀ L₁ L₂ L₃).symm e.1, e.2⟩
    constructor
    · intro h
      cases hp : parentTreeEdge y with
      | none => rw [hp] at h; simp at h
      | some em' =>
        rw [hp] at h
        simp only [Option.map_some, Option.some.injEq] at h
        have hval : torusEdgeEquiv L₀ L₁ L₂ L₃ em'.1 = e.1 := congrArg Subtype.val h
        have hem' : em'.1 = (torusEdgeEquiv L₀ L₁ L₂ L₃).symm e.1 := by
          rw [← hval, Equiv.symm_apply_apply]
        have hdst : shiftAxis em'.1.1 em'.1.2 = y := (parentTreeEdge_spec y em').mp hp
        simp only [periodicTorus4D, ← hem', hdst, y, Equiv.apply_symm_apply]
    · intro hdst
      simp only [periodicTorus4D] at hdst
      have hshift : shiftAxis em.1.1 em.1.2 = y := by
        dsimp only [y, em]
        rw [← hdst, Equiv.symm_apply_apply]
      have hp : parentTreeEdge y = some em := (parentTreeEdge_spec y em).mpr hshift
      rw [hp]
      simp only [Option.map_some, Option.some.injEq]
      apply Subtype.ext
      exact Equiv.apply_symm_apply (torusEdgeEquiv L₀ L₁ L₂ L₃) e.1
  depth_lt e := by
    simp only [periodicTorus4D, Equiv.symm_apply_apply]
    have h := vertDepth_shiftAxis_of_isTreeEdge e.2
    omega

/-- The lexicographic spanning tree has the origin as its only root. -/
theorem torusSpanningTree_parentEdge_eq_none_iff (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (v : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).V) :
    (torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).parentEdge v = none ↔
      v = torusVertEquiv L₀ L₁ L₂ L₃ (rootVert L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) := by
  dsimp only [torusSpanningTree]
  rw [Option.map_eq_none_iff, parentTreeEdge_eq_none_iff h₀ h₁ h₂ h₃]
  exact (torusVertEquiv L₀ L₁ L₂ L₃).symm_apply_eq

/-- **Exact Spanning-Tree Edge Count (`V - 1` Edges):**
    `(Finset.univ.filter (isTreeFin L₀ L₁ L₂ L₃)).card = L₀ * L₁ * L₂ * L₃ - 1`. -/
theorem torusSpanningTree_card (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (Finset.univ.filter (isTreeFin L₀ L₁ L₂ L₃)).card = L₀ * L₁ * L₂ * L₃ - 1 := by
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let F := torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let r : Fin L.V := torusVertEquiv L₀ L₁ L₂ L₃ (rootVert L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
  have hF_none : ∀ v : Fin L.V, F.parentEdge v = none ↔ v = r :=
    torusSpanningTree_parentEdge_eq_none_iff L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let eBij : { e : Fin L.E // isTreeFin L₀ L₁ L₂ L₃ e } ≃ { v : Fin L.V // v ≠ r } :=
    { toFun := fun e => ⟨L.dst e.1, by
        intro hEq
        have h1 : F.parentEdge (L.dst e.1) = some e := (F.parentEdge_spec _ _).mpr rfl
        have h2 : F.parentEdge (L.dst e.1) = none := (hF_none _).mpr hEq
        rw [h2] at h1
        cases h1⟩
      invFun := fun v =>
        match h : F.parentEdge v.1 with
        | some e => e
        | none => absurd ((hF_none v.1).mp h) v.2
      left_inv := fun e => by
        dsimp only
        have h : F.parentEdge (L.dst e.1) = some e := (F.parentEdge_spec _ _).mpr rfl
        split
        · next e' he' => rw [h] at he'; exact Option.some.inj he'.symm
        · next hnone => rw [h] at hnone; cases hnone
      right_inv := fun v => by
        dsimp only
        apply Subtype.ext
        split
        · next e he => exact (F.parentEdge_spec v.1 e).mp he
        · next hnone => exact absurd ((hF_none v.1).mp hnone) v.2 }
  have hcard1 : (Finset.univ.filter (isTreeFin L₀ L₁ L₂ L₃)).card =
      Fintype.card { e : Fin L.E // isTreeFin L₀ L₁ L₂ L₃ e } := by
    rw [Fintype.card_subtype]
    rfl
  have hcard2 : Fintype.card { v : Fin L.V // v ≠ r } = L.V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard1, Fintype.card_congr eBij, hcard2]
  rfl

/-- **Exact Non-Tree (Physical) Edge Count (`3 V + 1` Edges):**
    `(Finset.univ.filter (fun e => ¬ isTreeFin L₀ L₁ L₂ L₃ e)).card = 3 * (L₀ * L₁ * L₂ * L₃) + 1`. -/
theorem torusSpanningTree_nonTree_card (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (Finset.univ.filter (fun e => ¬ isTreeFin L₀ L₁ L₂ L₃ e)).card =
      3 * (L₀ * L₁ * L₂ * L₃) + 1 :=
  nonTree_card_4d_spanningTree (L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
    (torusVolume_pos h₀ h₁ h₂ h₃) rfl (isTreeFin L₀ L₁ L₂ L₃)
    (torusSpanningTree_card L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)

/-- Gauge orbits on the periodic Wilson torus use its lexicographic tree coordinates
modulo simultaneous conjugation. The number of coordinates is given by
`torusSpanningTree_nonTree_card`. -/
def periodicGaugeOrbitEquivAxialConjugacy (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    GaugeOrbit (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) ≃ᵐ
      AxialConjugacy (4 * (L₀ * L₁ * L₂ * L₃)) (isTreeFin L₀ L₁ L₂ L₃) :=
  gaugeOrbitEquivAxialConjugacy (torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) _
    (fun v => (torusSpanningTree_parentEdge_eq_none_iff L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ v).mp)


/-- The canonical Wilson probability measure on physical gauge orbits transports to
the simultaneous-conjugacy quotient of the weighted off-tree product Haar law. -/
theorem map_periodicGaugeOrbitEquivAxialConjugacy_wilsonMeasure (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) (β : ℝ) :
    let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
    let isTree := isTreeFin L₀ L₁ L₂ L₃
    let μ := prodHaarMeasure L.E canonicalHaarSU2
    Measure.map (periodicGaugeOrbitEquivAxialConjugacy L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
      (Measure.map (gaugeOrbit L) (wilsonMeasure β L μ)) =
      Measure.map (axialConjugacy isTree)
        ((ENNReal.ofReal (wilsonZ β L μ))⁻¹ •
          (Measure.pi fun _ : {e : Fin L.E // ¬ isTree e} => canonicalHaarSU2).withDensity
            (fun X => ENNReal.ofReal (wilsonBoltzmann β L (combineTreeNonTree isTree (fun _ => 1) X)))) := by
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let isTree := isTreeFin L₀ L₁ L₂ L₃
  let μ := prodHaarMeasure L.E canonicalHaarSU2
  let T := torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let equiv := periodicGaugeOrbitEquivAxialConjugacy L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  change Measure.map equiv (Measure.map (gaugeOrbit L) (wilsonMeasure β L μ)) = _
  rw [Measure.map_map equiv.measurable (measurable_gaugeOrbit L)]
  change Measure.map (axialConjugacy isTree ∘ axialCoordinates T) (wilsonMeasure β L μ) = _
  have hclass : Measurable (axialConjugacy isTree) := measurable_quotient_mk''
  rw [← Measure.map_map hclass (continuous_axialCoordinates T).measurable]
  exact congrArg (Measure.map (axialConjugacy isTree))
    (map_wilsonMeasure_axialCoordinates β T canonicalHaarSU2)

-- ============================================================================
-- Section 3: Exact 4-Axis Cyclic-Shift Invariance of the Wilson Action & Measure
-- ============================================================================

/-- Cyclic vertex shift `x ↦ x + e_μ` as an equivalence on `TorusVert`. -/
def shiftVert (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) :
    TorusVert L₀ L₁ L₂ L₃ ≃ TorusVert L₀ L₁ L₂ L₃ where
  toFun x := shiftAxis x μ
  invFun x := shiftAxisInv x μ
  left_inv x := shiftAxisInv_shiftAxis x μ
  right_inv x := shiftAxis_shiftAxisInv x μ

/-- Cyclic edge shift `(x, α) ↦ (x + e_μ, α)` as an equivalence on `Fin (4 * V)`. -/
def shiftEdge (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) :
    Fin (4 * (L₀ * L₁ * L₂ * L₃)) ≃ Fin (4 * (L₀ * L₁ * L₂ * L₃)) :=
  (torusEdgeEquiv L₀ L₁ L₂ L₃).symm.trans
    ((Equiv.prodCongr (shiftVert L₀ L₁ L₂ L₃ μ) (Equiv.refl (Fin 4))).trans
      (torusEdgeEquiv L₀ L₁ L₂ L₃))

/-- Cyclic plaquette shift `(x, π) ↦ (x + e_μ, π)` as an equivalence on `Fin (6 * V)`. -/
def shiftPlaq (L₀ L₁ L₂ L₃ : ℕ) (μ : Fin 4) :
    Fin (6 * (L₀ * L₁ * L₂ * L₃)) ≃ Fin (6 * (L₀ * L₁ * L₂ * L₃)) :=
  (torusPlaqEquiv L₀ L₁ L₂ L₃).symm.trans
    ((Equiv.prodCongr (shiftVert L₀ L₁ L₂ L₃ μ) (Equiv.refl (Fin 6))).trans
      (torusPlaqEquiv L₀ L₁ L₂ L₃))

lemma periodicTorus4D_plaqEdges_shiftPlaq (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (μ : Fin 4) (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) (k : Fin 4) :
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges (shiftPlaq L₀ L₁ L₂ L₃ μ p) k =
      shiftEdge L₀ L₁ L₂ L₃ μ ((periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).plaqEdges p k) := by
  simp only [periodicTorus4D, shiftPlaq, shiftEdge, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongr_apply]
  congr 1
  fin_cases k
  · rfl
  · simp only [torusPlaqEdge, shiftVert, Equiv.coe_fn_mk]
    exact Prod.ext (shiftAxis_comm _ _ _) rfl
  · simp only [torusPlaqEdge, shiftVert, Equiv.coe_fn_mk]
    exact Prod.ext (shiftAxis_comm _ _ _) rfl
  · rfl

/-- Plaquette holonomies transform covariantly under cyclic shifts along any axis `μ : Fin 4`. -/
lemma plaqHolonomy_comp_shiftEdge (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (μ : Fin 4) (U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃)))
    (p : Fin (6 * (L₀ * L₁ * L₂ * L₃))) :
    plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (U ∘ shiftEdge L₀ L₁ L₂ L₃ μ) p =
      plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) U
        (shiftPlaq L₀ L₁ L₂ L₃ μ p) := by
  unfold plaqHolonomy orientedLink
  simp only [Function.comp_apply, ← periodicTorus4D_plaqEdges_shiftPlaq L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ μ p]
  rfl

/-- **Exact 4-Axis Cyclic-Shift Invariance of the Wilson Action on `periodicTorus4D`:** -/
theorem wilsonAction_comp_shiftEdge (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (μ : Fin 4) (U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃))) :
    wilsonAction β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (U ∘ shiftEdge L₀ L₁ L₂ L₃ μ) =
      wilsonAction β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) U := by
  unfold wilsonAction
  congr 1
  simp_rw [plaqHolonomy_comp_shiftEdge L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ μ U]
  exact Equiv.sum_comp (shiftPlaq L₀ L₁ L₂ L₃ μ)
    (fun p => halfTr (plaqHolonomy (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) U p))

/-- **Exact 4-Axis Cyclic-Shift Invariance of `wilsonBoltzmann` on `periodicTorus4D`:** -/
theorem wilsonBoltzmann_comp_shiftEdge (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (μ : Fin 4) (U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃))) :
    wilsonBoltzmann β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (U ∘ shiftEdge L₀ L₁ L₂ L₃ μ) =
      wilsonBoltzmann β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) U := by
  unfold wilsonBoltzmann
  rw [wilsonAction_comp_shiftEdge]

/-- **Exact 4-Axis Cyclic-Shift Preservation of `prodHaarMeasure` on `periodicTorus4D`:** -/
theorem measurePreserving_prodHaar_shiftEdge (L₀ L₁ L₂ L₃ : ℕ)
    (μH : Measure SU2) [IsProbabilityMeasure μH] (μ : Fin 4) :
    MeasurePreserving
      (fun U : GaugeConfig (4 * (L₀ * L₁ * L₂ * L₃)) => U ∘ shiftEdge L₀ L₁ L₂ L₃ μ)
      (prodHaarMeasure (4 * (L₀ * L₁ * L₂ * L₃)) μH)
      (prodHaarMeasure (4 * (L₀ * L₁ * L₂ * L₃)) μH) := by
  unfold prodHaarMeasure
  have h := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : Fin (4 * (L₀ * L₁ * L₂ * L₃)) => μH) (shiftEdge L₀ L₁ L₂ L₃ μ).symm
  convert h using 1
  funext U e
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

/-- **Exact 4-Axis Cyclic-Shift Preservation of the Physical `SU(2)` Wilson Measure:**
    For every axis `μ : Fin 4`, the configuration shift `U ↦ U ∘ shiftEdge μ` preserves
    `wilsonMeasure β (periodicTorus4D ...) (prodHaarMeasure _ μH)`. -/
theorem measurePreserving_wilsonMeasure_shiftEdge (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (μH : Measure SU2) [IsProbabilityMeasure μH] (μ : Fin 4) :
    MeasurePreserving
      (fun U : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E =>
        U ∘ shiftEdge L₀ L₁ L₂ L₃ μ)
      (wilsonMeasure β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E μH))
      (wilsonMeasure β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E μH)) := by
  let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
  let T : GaugeConfig L.E → GaugeConfig L.E := fun U => U ∘ shiftEdge L₀ L₁ L₂ L₃ μ
  let μ0 := prodHaarMeasure L.E μH
  have hmp0 : MeasurePreserving T μ0 μ0 :=
    measurePreserving_prodHaar_shiftEdge L₀ L₁ L₂ L₃ μH μ
  have hmeas_w : Measurable (fun U : GaugeConfig L.E => ENNReal.ofReal (wilsonBoltzmann β L U)) :=
    (continuous_wilsonBoltzmann β L).measurable.ennreal_ofReal
  change MeasurePreserving T (wilsonMeasure β L μ0) (wilsonMeasure β L μ0)
  refine ⟨hmp0.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hmp0.measurable hs]
  unfold wilsonMeasure
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [withDensity_apply _ (hmp0.measurable hs), withDensity_apply _ hs]
  have hinv : ∀ U : GaugeConfig L.E,
      ENNReal.ofReal (wilsonBoltzmann β L U) = ENNReal.ofReal (wilsonBoltzmann β L (T U)) :=
    fun U => congrArg ENNReal.ofReal
      (wilsonBoltzmann_comp_shiftEdge L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ β μ U).symm
  calc
    ∫⁻ U in T ⁻¹' s, ENNReal.ofReal (wilsonBoltzmann β L U) ∂μ0
      = ∫⁻ U in T ⁻¹' s, ENNReal.ofReal (wilsonBoltzmann β L (T U)) ∂μ0 := by
          refine setLIntegral_congr_fun (hmp0.measurable hs) (fun U _ => hinv U)
    _ = ∫⁻ V in s, ENNReal.ofReal (wilsonBoltzmann β L V) ∂(Measure.map T μ0) := by
          symm
          exact setLIntegral_map hs hmeas_w hmp0.measurable
    _ = ∫⁻ V in s, ENNReal.ofReal (wilsonBoltzmann β L V) ∂μ0 := by
          rw [hmp0.map_eq]

/-- **Exact 4-Axis Cyclic-Shift Invariance of `wilsonExpect` on `periodicTorus4D`:** -/
theorem wilsonExpect_comp_shiftEdge (L₀ L₁ L₂ L₃ : ℕ)
    (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (μH : Measure SU2) [IsProbabilityMeasure μH] (μ : Fin 4)
    (F : GaugeConfig (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E → ℝ)
    (hF_meas : AEStronglyMeasurable F
      (wilsonMeasure β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E μH))) :
    wilsonExpect β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E μH)
        (fun U => F (U ∘ shiftEdge L₀ L₁ L₂ L₃ μ)) =
      wilsonExpect β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
        (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E μH) F := by
  rw [← integral_wilsonMeasure_eq_wilsonExpect, ← integral_wilsonMeasure_eq_wilsonExpect]
  have hmp := measurePreserving_wilsonMeasure_shiftEdge L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ β μH μ
  conv_rhs => rw [← hmp.map_eq]
  exact (integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF_meas)).symm

-- ============================================================================
-- Section 4: Unconditional Instantiation on `periodicTorus4D`
--            (Gauge-Fixed Free Energy, Chessboard `κ` Discharge & Elitzur)
-- ============================================================================

/-- **Unconditional Gauge-Fixed Per-Site Free-Energy Bound on `periodicTorus4D`:**
    With ZERO abstract `E = 4 V`, `P = 6 V`, or spanning-tree hypotheses, every concrete
    4D periodic torus `L₀ × L₁ × L₂ × L₃` (`2 ≤ L_μ`, `V = L₀ * L₁ * L₂ * L₃`) satisfies
    `-(1 / V) * log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤ kappaGaugeFixed4D V β`
    for all `1 ≤ β`. -/
theorem periodicTorus4D_neg_log_smallFieldZ_gaugeFixed_per_site
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    {β : ℝ} (hβ : 1 ≤ β)
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
    (hLaw : HasWeylSemicircleLaw μH) :
    -(1 / ((L₀ * L₁ * L₂ * L₃ : ℕ) : ℝ)) *
        Real.log (smallFieldZ β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
          (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E μH)) ≤
      kappaGaugeFixed4D (L₀ * L₁ * L₂ * L₃) β :=
  neg_log_smallFieldZ_4d_gaugeFixed_per_site hβ
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
    (torusVolume_pos h₀ h₁ h₂ h₃) rfl rfl μH hLaw
    (isTreeFin L₀ L₁ L₂ L₃)
    (torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
    (torusSpanningTree_card L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)

/-- **Unconditional Volume-Uniform Gauge-Fixed Free-Energy & Chessboard `κ` Discharge
    on the Concrete 4D Periodic Torus `periodicTorus4D`:**
    For any defect threshold `ε > 0`, there exists a single explicit threshold `β₀(ε) ≥ 1`,
    independent of `(L₀, L₁, L₂, L₃)`, such that on EVERY 4D periodic torus `L₀ × L₁ × L₂ × L₃`
    (`2 ≤ L_μ`, `V = L₀ * L₁ * L₂ * L₃`), for every bi-invariant probability measure `μH`
    with `HasWeylSemicircleLaw μH`, and every `β ≥ β₀`:
    1. `-(1 / V) * log (smallFieldZ β L ...) ≤ kappaGaugeFixed4D V β`,
    2. `1 / smallFieldZ β L ... ≤ exp (kappaGaugeFixed4D V β * V)`,
    3. `0 < (1 / 2) * β * ε * 6 ∧ (1 / 2) * β * ε * 6 ≤ β * ε * 6 - kappaGaugeFixed4D V β`. -/
theorem periodicTorus4D_gaugeFixed_free_energy_and_kappa_discharged
    {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧
      ∀ (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
        (μH : Measure SU2) [IsProbabilityMeasure μH]
        [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant]
        (_hLaw : HasWeylSemicircleLaw μH)
        (β : ℝ), β₀ ≤ β →
        let L := periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃
        let V := L₀ * L₁ * L₂ * L₃
        (-(1 / (V : ℝ)) * Real.log (smallFieldZ β L (prodHaarMeasure L.E μH)) ≤
            kappaGaugeFixed4D V β) ∧
          (1 / smallFieldZ β L (prodHaarMeasure L.E μH) ≤
            Real.exp (kappaGaugeFixed4D V β * (V : ℝ))) ∧
          0 < (1 / 2 : ℝ) * β * ε * 6 ∧
          (1 / 2 : ℝ) * β * ε * 6 ≤ β * ε * 6 - kappaGaugeFixed4D V β := by
  obtain ⟨β₀, hβ₀_ge1, hdisch⟩ :=
    chessboard_weak_coupling_kappa_discharged_uniform (ε := ε) (c_p := 6) hε (by norm_num)
  refine ⟨β₀, hβ₀_ge1, ?_⟩
  intro L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ μH _ _ _ hLaw β hβ
  have hβ1 : 1 ≤ β := le_trans hβ₀_ge1 hβ
  have hfe := periodicTorus4D_neg_log_smallFieldZ_gaugeFixed_per_site
    L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ hβ1 μH hLaw
  have hkap := hdisch
    (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
    (L₀ * L₁ * L₂ * L₃)
    (torusVolume_pos h₀ h₁ h₂ h₃) rfl rfl
    μH hLaw
    (isTreeFin L₀ L₁ L₂ L₃)
    (torusSpanningTree L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
    (torusSpanningTree_card L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
    β hβ
  exact ⟨hfe, hkap.1, hkap.2.1, hkap.2.2⟩

/-- **Unconditional Elitzur's Theorem on Every Link of `periodicTorus4D`:**
    Because `2 ≤ L_μ` guarantees `src e ≠ dst e` for every link `e`, the physical
    `canonicalHaarSU2` Wilson expectation of `halfTr (U e)` vanishes identically. -/
theorem periodicTorus4D_elitzur_zero
    (L₀ L₁ L₂ L₃ : ℕ) (h₀ : 2 ≤ L₀) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (β : ℝ) (e : Fin (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E) :
    ∫ U, halfTr (U e)
        ∂(wilsonMeasure β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃)
          (prodHaarMeasure (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃).E canonicalHaarSU2)) = 0 :=
  elitzur_canonical_wilsonMeasure_zero β (periodicTorus4D L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃) e
    (periodicTorus4D_src_ne_dst L₀ L₁ L₂ L₃ h₀ h₁ h₂ h₃ e)

end

end MathIR.YM.SU2PeriodicTorus4D

#print axioms MathIR.YM.SU2PeriodicTorus4D.periodicTorus4D
#print axioms MathIR.YM.SU2PeriodicTorus4D.periodicTorus4D_src_ne_dst
#print axioms MathIR.YM.SU2PeriodicTorus4D.torusSpanningTree
#print axioms MathIR.YM.SU2PeriodicTorus4D.torusSpanningTree_card
#print axioms MathIR.YM.SU2PeriodicTorus4D.torusSpanningTree_nonTree_card
#print axioms MathIR.YM.SU2PeriodicTorus4D.wilsonAction_comp_shiftEdge
#print axioms MathIR.YM.SU2PeriodicTorus4D.wilsonBoltzmann_comp_shiftEdge
#print axioms MathIR.YM.SU2PeriodicTorus4D.measurePreserving_prodHaar_shiftEdge
#print axioms MathIR.YM.SU2PeriodicTorus4D.measurePreserving_wilsonMeasure_shiftEdge
#print axioms MathIR.YM.SU2PeriodicTorus4D.wilsonExpect_comp_shiftEdge
#print axioms MathIR.YM.SU2PeriodicTorus4D.periodicTorus4D_neg_log_smallFieldZ_gaugeFixed_per_site
#print axioms MathIR.YM.SU2PeriodicTorus4D.periodicTorus4D_gaugeFixed_free_energy_and_kappa_discharged
#print axioms MathIR.YM.SU2PeriodicTorus4D.periodicTorus4D_elitzur_zero

#print axioms MathIR.YM.SU2PeriodicTorus4D.periodicGaugeOrbitEquivAxialConjugacy

#print axioms MathIR.YM.SU2PeriodicTorus4D.map_periodicGaugeOrbitEquivAxialConjugacy_wilsonMeasure

#print axioms MathIR.YM.SU2PeriodicTorus4D.torusDiagonalMetricLogZ_weyl_hasDerivAt
#print axioms MathIR.YM.SU2PeriodicTorus4D.torusDiagonalMetricLinearizedLogZ_hasDerivAt_zero

#print axioms MathIR.YM.SU2PeriodicTorus4D.torusDiagonalMetricLogZ_hasDerivAt_zero
