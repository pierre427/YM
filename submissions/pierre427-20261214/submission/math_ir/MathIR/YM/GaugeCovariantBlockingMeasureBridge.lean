/-
  MathIR/YM/GaugeCovariantBlockingMeasureBridge.lean
  --------------------------------------------------
  Concrete `SU(2) ≅ S³` Gauge-Covariant Blocking Transformation and
  Pushforward Renormalization-Group Measure `μ^{(k+1)} = B_{k*} μ^{(k)}`
  (`leanprover/lean4:v4.32.0`, Mathlib-backed, zero `sorry`, zero custom axioms).

  Addresses Priority D of `proofs/audits/YM_CONSTRUCTIVE_DIRECTIVE.md` (Categories C & D):
  moving beyond algebraic/abstract RG error-summability templates by constructing:
  1. The actual continuous non-Abelian unit-quaternion group `SU(2) ≅ S³` (`SU2`) with
     proved group axioms (`mul_assoc`, `one_mul`, `mul_one`, `mul_inv_cancel`,
     `inv_mul_cancel`), non-Abelian witness, conjugation-invariant normalized half-trace
     `halfTr (g * u * g⁻¹) = halfTr u`, and Borel-compatible measurable structure with
     proved measurability of multiplication, inversion, and half-trace.
  2. Concrete lattice gauge configurations on any directed lattice graph `G`, local gauge
     transformations `gaugeTransform G g U e = g (src e) * U e * (g (tgt e))⁻¹`,
     oriented path holonomies `pathHolonomy`, and exact path-product gauge covariance
     (interior site factors `g(w)⁻¹ * g(w) = 1` cancel identically along any valid path).
  3. Concrete gauge-covariant blocking schemes `BlockingScheme G_fine G_coarse` mapping
     each coarse link `e` to the ordered path product of fine links along a valid fine path
     `γ(e)` connecting `embedSite (src e)` to `embedSite (tgt e)`, proved:
     - `blockMap_gauge_covariant` / `blockMap_comp_gaugeTransform` (exact Čech holonomy
       covariance under arbitrary fine gauge transformations),
     - `wilsonLoop_gauge_invariant` and `coarse_wilsonLoop_fine_gauge_invariant` (strict
       invariance of any closed coarse Wilson loop or plaquette trace),
     - `blockMap_measurable` (unconditional measurability on the product configuration space),
     - Concrete non-vacuity witness `hypercubic4D_axialBlocking L` on the actual 4D
       hypercubic lattice `ℤ⁴` for arbitrary blocking scale factor `L : ℕ`.
  4. Actual Mathlib pushforward blocked RG measure `blockedMeasure B μ := μ.map B` and
     its iterated `k`-scale RG tower `su2_iteratedBlockedMeasure`:
     - `blockedMeasure_isProbabilityMeasure` (preserves probability normalization),
     - `blockedMeasure_gauge_invariant` (strict invariance of `μ^{(k+1)}` under coarse
       gauge transformations whenever `μ^{(k)}` is fine-gauge-invariant and `B` is
       gauge-covariant),
     - `blockedMeasure_observable_eq` (exact Bochner expectation change-of-variables
       `∫ U', F U' ∂(B_* μ) = ∫ U, F (B U) ∂μ`),
     - `blockedMeasure_comp` (functorial composition `(B₂)_* ((B₁)_* μ) = (B₂ ∘ B₁)_* μ`),
     - Unconditional `SU2` specializations (`su2_blockedMeasure_isProbabilityMeasure`,
       `su2_blockedMeasure_gauge_invariant`, `su2_blockedMeasure_wilsonLoop_eq`,
       `su2_blockedMeasure_comp`, `su2_iteratedBlockedMeasure_isProbabilityMeasure`,
       `su2_iteratedBlockedMeasure_gauge_invariant`).

  `what_it_does_not_establish`:
  - Does NOT compute the Radon–Nikodym density / effective action `S_{eff}^{(k+1)}` of
    `B_{k*} μ^{(k)}` relative to product Haar measure on the coarse lattice, nor separate
    relevant, marginal, and irrelevant effective interactions.
  - Does NOT prove Balaban small-field / large-field stability, contraction of irrelevant
    interactions `‖R_{k+1}‖_{k+1} ≤ q_k ‖R_k‖_k + ε_k`, compatibility of a specific
    blocking kernel with Osterwalder–Seiler reflection positivity, or existence of the
    continuum limit / positive mass gap of 4D `SU(2)` Yang–Mills theory.
  - Strictly `scope: "exploratory_research"`; makes no claim about `src/mlx2/` runtime code.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace MathIR.YM.GaugeCovariantBlockingMeasure

-- ============================================================================
-- Section 1: Concrete SU(2) ≅ S³ Unit Quaternion Group
-- ============================================================================

/-- Actual continuous `SU(2) ≅ S³` realized as unit quaternions
    `q = a + b i + c j + d k` with `a² + b² + c² + d² = 1`.
    In the fundamental `2 × 2` unitary representation
    `U(q) = [[a + i b, c + i d], [-c + i d, a - i b]]`,
    the normalized half-trace `(1 / 2) ReTr(U(q))` is `q.a`. -/
@[ext]
structure SU2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  norm_sq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1

namespace SU2

/-- Identity element `1 ∈ SU(2)`. -/
def one : SU2 where
  a := 1
  b := 0
  c := 0
  d := 0
  norm_sq := by ring

/-- Hamilton quaternion multiplication on `SU(2) ≅ S³`, preserving unit norm
    via Euler's four-square identity. -/
def mul (u v : SU2) : SU2 where
  a := u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d
  b := u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c
  c := u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b
  d := u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a
  norm_sq := by
    have h4 :
        (u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d) ^ 2 +
        (u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c) ^ 2 +
        (u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b) ^ 2 +
        (u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a) ^ 2 =
        (u.a ^ 2 + u.b ^ 2 + u.c ^ 2 + u.d ^ 2) *
        (v.a ^ 2 + v.b ^ 2 + v.c ^ 2 + v.d ^ 2) := by ring
    rw [h4, u.norm_sq, v.norm_sq, mul_one]

/-- Quaternion conjugate inverse `u⁻¹ = u*` on `SU(2) ≅ S³`. -/
def inv (u : SU2) : SU2 where
  a := u.a
  b := -u.b
  c := -u.c
  d := -u.d
  norm_sq := by
    have h : u.a ^ 2 + (-u.b) ^ 2 + (-u.c) ^ 2 + (-u.d) ^ 2 =
        u.a ^ 2 + u.b ^ 2 + u.c ^ 2 + u.d ^ 2 := by ring
    rw [h, u.norm_sq]

instance : One SU2 := ⟨SU2.one⟩
instance : Mul SU2 := ⟨SU2.mul⟩
instance : Inv SU2 := ⟨SU2.inv⟩

@[simp] theorem one_a : (1 : SU2).a = 1 := rfl
@[simp] theorem one_b : (1 : SU2).b = 0 := rfl
@[simp] theorem one_c : (1 : SU2).c = 0 := rfl
@[simp] theorem one_d : (1 : SU2).d = 0 := rfl

@[simp] theorem mul_a (u v : SU2) :
    (u * v).a = u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d := rfl
@[simp] theorem mul_b (u v : SU2) :
    (u * v).b = u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c := rfl
@[simp] theorem mul_c (u v : SU2) :
    (u * v).c = u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b := rfl
@[simp] theorem mul_d (u v : SU2) :
    (u * v).d = u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a := rfl

@[simp] theorem inv_a (u : SU2) : u⁻¹.a = u.a := rfl
@[simp] theorem inv_b (u : SU2) : u⁻¹.b = -u.b := rfl
@[simp] theorem inv_c (u : SU2) : u⁻¹.c = -u.c := rfl
@[simp] theorem inv_d (u : SU2) : u⁻¹.d = -u.d := rfl

/-- Associativity of `SU(2)` multiplication. -/
theorem mul_assoc (u v w : SU2) : u * v * w = u * (v * w) := by
  ext <;> simp <;> ring

/-- Left identity in `SU(2)`. -/
theorem one_mul (u : SU2) : 1 * u = u := by
  ext <;> simp

/-- Right identity in `SU(2)`. -/
theorem mul_one (u : SU2) : u * 1 = u := by
  ext <;> simp

/-- Left inverse cancellation in `SU(2)`. -/
theorem inv_mul_cancel (u : SU2) : u⁻¹ * u = 1 := by
  ext
  · simp
    have h := u.norm_sq
    linarith
  · simp; ring
  · simp; ring
  · simp; ring

/-- Right inverse cancellation in `SU(2)`. -/
theorem mul_inv_cancel (u : SU2) : u * u⁻¹ = 1 := by
  ext
  · simp
    have h := u.norm_sq
    linarith
  · simp; ring
  · simp; ring
  · simp; ring

instance : Group SU2 where
  mul := SU2.mul
  one := SU2.one
  inv := SU2.inv
  mul_assoc := SU2.mul_assoc
  one_mul := SU2.one_mul
  mul_one := SU2.mul_one
  inv_mul_cancel := SU2.inv_mul_cancel

/-- Standard quaternion generator `i ∈ SU(2)`. -/
def qi : SU2 where
  a := 0; b := 1; c := 0; d := 0
  norm_sq := by ring

/-- Standard quaternion generator `j ∈ SU(2)`. -/
def qj : SU2 where
  a := 0; b := 0; c := 1; d := 0
  norm_sq := by ring

/-- `SU(2)` is genuinely non-Abelian (`i * j ≠ j * i`). -/
theorem nonabelian : qi * qj ≠ qj * qi := by
  intro h
  have hd : (qi * qj).d = (qj * qi).d := congrArg SU2.d h
  simp [qi, qj] at hd
  linarith

/-- Normalized fundamental half-trace `(1 / 2) ReTr(U) = u.a`. -/
def halfTr (u : SU2) : ℝ := u.a

@[simp] theorem halfTr_one : halfTr 1 = 1 := rfl

@[simp] theorem halfTr_inv (u : SU2) : halfTr u⁻¹ = halfTr u := rfl

/-- Cyclicity of the `SU(2)` half-trace: `halfTr (u * v) = halfTr (v * u)`. -/
theorem halfTr_mul_comm (u v : SU2) : halfTr (u * v) = halfTr (v * u) := by
  simp [halfTr]
  ring

/-- Exact conjugation invariance of the `SU(2)` half-trace:
    `halfTr (g * u * g⁻¹) = halfTr u`. -/
theorem halfTr_conj (g u : SU2) : halfTr (g * u * g⁻¹) = halfTr u := by
  rw [halfTr_mul_comm, ← _root_.mul_assoc, _root_.inv_mul_cancel, _root_.one_mul]

/-- Uniform bound `|halfTr u| ≤ 1` for every `u ∈ SU(2)`. -/
theorem abs_halfTr_le_one (u : SU2) : |halfTr u| ≤ 1 := by
  have hsq : u.a ^ 2 ≤ 1 := by
    have h := u.norm_sq
    nlinarith [sq_nonneg u.b, sq_nonneg u.c, sq_nonneg u.d]
  have h1 : -1 ≤ u.a := by nlinarith
  have h2 : u.a ≤ 1 := by nlinarith
  exact abs_le.mpr ⟨h1, h2⟩

/-- Embedding of `SU(2) ≅ S³` into `ℝ⁴`. -/
def toR4 (u : SU2) : ℝ × ℝ × ℝ × ℝ := (u.a, u.b, u.c, u.d)

/-- Borel-compatible measurable space on `SU(2)` induced from `ℝ⁴`. -/
instance : MeasurableSpace SU2 :=
  MeasurableSpace.comap toR4 inferInstance

theorem measurable_iff_toR4 {α : Type*} [MeasurableSpace α] {f : α → SU2} :
    Measurable f ↔ Measurable (toR4 ∘ f) := by
  rw [measurable_iff_comap_le, measurable_iff_comap_le]
  change MeasurableSpace.comap f (MeasurableSpace.comap toR4 inferInstance) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp]

theorem measurable_a : Measurable SU2.a := by
  have h : SU2.a = Prod.fst ∘ toR4 := rfl
  rw [h]
  exact measurable_fst.comp (comap_measurable toR4)

theorem measurable_b : Measurable SU2.b := by
  have h : SU2.b = (Prod.fst ∘ Prod.snd) ∘ toR4 := rfl
  rw [h]
  exact (measurable_fst.comp measurable_snd).comp (comap_measurable toR4)

theorem measurable_c : Measurable SU2.c := by
  have h : SU2.c = (Prod.fst ∘ Prod.snd ∘ Prod.snd) ∘ toR4 := rfl
  rw [h]
  exact (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable toR4)

theorem measurable_d : Measurable SU2.d := by
  have h : SU2.d = (Prod.snd ∘ Prod.snd ∘ Prod.snd) ∘ toR4 := rfl
  rw [h]
  exact (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (comap_measurable toR4)

/-- `SU(2)` half-trace is measurable. -/
theorem measurable_halfTr : Measurable halfTr := measurable_a

/-- `SU(2)` inversion is measurable. -/
theorem measurable_inv : Measurable (fun u : SU2 => u⁻¹) := by
  rw [measurable_iff_toR4]
  change Measurable (fun u : SU2 => (u.a, -u.b, -u.c, -u.d))
  exact measurable_a.prodMk (measurable_b.neg.prodMk (measurable_c.neg.prodMk measurable_d.neg))

/-- `SU(2)` group multiplication is jointly measurable on `SU2 × SU2`. -/
theorem measurable_mul : Measurable (fun p : SU2 × SU2 => p.1 * p.2) := by
  rw [measurable_iff_toR4]
  have ha1 : Measurable (fun p : SU2 × SU2 => p.1.a) := measurable_a.comp measurable_fst
  have hb1 : Measurable (fun p : SU2 × SU2 => p.1.b) := measurable_b.comp measurable_fst
  have hc1 : Measurable (fun p : SU2 × SU2 => p.1.c) := measurable_c.comp measurable_fst
  have hd1 : Measurable (fun p : SU2 × SU2 => p.1.d) := measurable_d.comp measurable_fst
  have ha2 : Measurable (fun p : SU2 × SU2 => p.2.a) := measurable_a.comp measurable_snd
  have hb2 : Measurable (fun p : SU2 × SU2 => p.2.b) := measurable_b.comp measurable_snd
  have hc2 : Measurable (fun p : SU2 × SU2 => p.2.c) := measurable_c.comp measurable_snd
  have hd2 : Measurable (fun p : SU2 × SU2 => p.2.d) := measurable_d.comp measurable_snd
  have hA : Measurable (fun p : SU2 × SU2 => (p.1 * p.2).a) :=
    (((ha1.mul ha2).sub (hb1.mul hb2)).sub (hc1.mul hc2)).sub (hd1.mul hd2)
  have hB : Measurable (fun p : SU2 × SU2 => (p.1 * p.2).b) :=
    (((ha1.mul hb2).add (hb1.mul ha2)).add (hc1.mul hd2)).sub (hd1.mul hc2)
  have hC : Measurable (fun p : SU2 × SU2 => (p.1 * p.2).c) :=
    (((ha1.mul hc2).sub (hb1.mul hd2)).add (hc1.mul ha2)).add (hd1.mul hb2)
  have hD : Measurable (fun p : SU2 × SU2 => (p.1 * p.2).d) :=
    (((ha1.mul hd2).add (hb1.mul hc2)).sub (hc1.mul hb2)).add (hd1.mul ha2)
  exact hA.prodMk (hB.prodMk (hC.prodMk hD))

theorem measurable_mul_of {α : Type*} [MeasurableSpace α] {f g : α → SU2}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => f x * g x) :=
  measurable_mul.comp (hf.prodMk hg)

end SU2

-- ============================================================================
-- Section 2: Directed Lattice Graphs, Gauge Transformations & Path Holonomies
-- ============================================================================

/-- A directed lattice graph with sites `V` and oriented links `E`. -/
structure LatticeGraph where
  V : Type
  E : Type
  src : E → V
  tgt : E → V

/-- Configuration space of `SU(2)` link variables on a lattice graph `G`. -/
abbrev GaugeCfg (G : LatticeGraph) : Type := G.E → SU2

/-- Local gauge transformation acting on link variables:
    `(gaugeTransform G g U) e = g (src e) * U e * (g (tgt e))⁻¹`. -/
def gaugeTransform (G : LatticeGraph) (g : G.V → SU2) (U : GaugeCfg G) : GaugeCfg G :=
  fun e => g (G.src e) * U e * (g (G.tgt e))⁻¹

/-- Identity gauge transformation acts trivially. -/
theorem gaugeTransform_one (G : LatticeGraph) (U : GaugeCfg G) :
    gaugeTransform G (fun _ => 1) U = U := by
  funext e
  simp [gaugeTransform]

/-- Local gauge transformations form a left group action on `GaugeCfg G`. -/
theorem gaugeTransform_mul (G : LatticeGraph) (g₁ g₂ : G.V → SU2) (U : GaugeCfg G) :
    gaugeTransform G (fun v => g₁ v * g₂ v) U =
      gaugeTransform G g₁ (gaugeTransform G g₂ U) := by
  funext e
  simp [gaugeTransform, mul_assoc, mul_inv_rev]

/-- Every local gauge transformation is measurable on the product configuration space. -/
theorem gaugeTransform_measurable (G : LatticeGraph) (g : G.V → SU2) :
    Measurable (gaugeTransform G g) := by
  refine measurable_pi_lambda _ (fun e => ?_)
  have h1 : Measurable (fun U : GaugeCfg G => g (G.src e) * U e) :=
    SU2.measurable_mul_of measurable_const (measurable_pi_apply e)
  exact SU2.measurable_mul_of h1 measurable_const

/-- An oriented traversal of a lattice link: forward (`rev = false`) or backward (`rev = true`). -/
structure OrientedEdge (G : LatticeGraph) where
  edge : G.E
  rev : Bool

/-- Starting site of an oriented edge traversal. -/
def stepSrc (G : LatticeGraph) (s : OrientedEdge G) : G.V :=
  if s.rev then G.tgt s.edge else G.src s.edge

/-- Ending site of an oriented edge traversal. -/
def stepTgt (G : LatticeGraph) (s : OrientedEdge G) : G.V :=
  if s.rev then G.src s.edge else G.tgt s.edge

/-- Link holonomy along a single oriented step (`U e` forward, `(U e)⁻¹` backward). -/
def evalStep (G : LatticeGraph) (U : GaugeCfg G) (s : OrientedEdge G) : SU2 :=
  if s.rev then (U s.edge)⁻¹ else U s.edge

/-- Single-step gauge covariance for both forward and reversed link traversals. -/
theorem evalStep_gauge_covariant (G : LatticeGraph) (g : G.V → SU2)
    (U : GaugeCfg G) (s : OrientedEdge G) :
    evalStep G (gaugeTransform G g U) s =
      g (stepSrc G s) * evalStep G U s * (g (stepTgt G s))⁻¹ := by
  cases h : s.rev <;> simp [evalStep, stepSrc, stepTgt, gaugeTransform, h, mul_assoc, mul_inv_rev]

theorem evalStep_measurable (G : LatticeGraph) (s : OrientedEdge G) :
    Measurable (fun U : GaugeCfg G => evalStep G U s) := by
  cases h : s.rev
  · simp only [evalStep, h, Bool.false_eq_true, ↓reduceIte]
    exact measurable_pi_apply s.edge
  · simp only [evalStep, h, ↓reduceIte]
    exact SU2.measurable_inv.comp (measurable_pi_apply s.edge)

/-- Valid directed path from site `u` to site `v` as a chain of oriented edges. -/
inductive IsPath (G : LatticeGraph) : G.V → G.V → List (OrientedEdge G) → Prop
  | nil (v : G.V) : IsPath G v v []
  | cons {u w v : G.V} (s : OrientedEdge G) (rest : List (OrientedEdge G))
      (hsrc : stepSrc G s = u) (htgt : stepTgt G s = w)
      (hrest : IsPath G w v rest) :
      IsPath G u v (s :: rest)

/-- Concatenation of valid paths is a valid path. -/
theorem IsPath.append {G : LatticeGraph} {u w v : G.V}
    {γ₁ γ₂ : List (OrientedEdge G)}
    (h₁ : IsPath G u w γ₁) (h₂ : IsPath G w v γ₂) :
    IsPath G u v (γ₁ ++ γ₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons s rest hsrc htgt _ ih =>
    exact IsPath.cons s _ hsrc htgt (ih h₂)

/-- Ordered path-product holonomy `U(γ) = U(s₁) * U(s₂) * ⋯ * U(s_r)`. -/
def pathHolonomy (G : LatticeGraph) (U : GaugeCfg G) : List (OrientedEdge G) → SU2
  | [] => 1
  | s :: rest => evalStep G U s * pathHolonomy G U rest

/-- Path holonomy is multiplicative under path concatenation. -/
theorem pathHolonomy_append (G : LatticeGraph) (U : GaugeCfg G)
    (γ₁ γ₂ : List (OrientedEdge G)) :
    pathHolonomy G U (γ₁ ++ γ₂) = pathHolonomy G U γ₁ * pathHolonomy G U γ₂ := by
  induction γ₁ with
  | nil => simp [pathHolonomy]
  | cons s rest ih => simp [pathHolonomy, ih, mul_assoc]

/-- **Exact Path-Product Gauge Covariance:**
    Along any valid chain of oriented edges `γ` from `u` to `v`, all interior gauge
    factors `g(w)⁻¹ * g(w) = 1` cancel identically, leaving only endpoint factors
    `g u * pathHolonomy G U γ * (g v)⁻¹`. -/
theorem pathHolonomy_gauge_covariant (G : LatticeGraph) {u v : G.V}
    {γ : List (OrientedEdge G)} (hγ : IsPath G u v γ)
    (g : G.V → SU2) (U : GaugeCfg G) :
    pathHolonomy G (gaugeTransform G g U) γ =
      g u * pathHolonomy G U γ * (g v)⁻¹ := by
  induction hγ with
  | nil v =>
    simp [pathHolonomy]
  | @cons u w v s rest hsrc htgt _ ih =>
    simp only [pathHolonomy]
    rw [evalStep_gauge_covariant, hsrc, htgt, ih]
    calc
      g u * evalStep G U s * (g w)⁻¹ * (g w * pathHolonomy G U rest * (g v)⁻¹)
          = g u * evalStep G U s * ((g w)⁻¹ * g w) * pathHolonomy G U rest * (g v)⁻¹ := by
              simp [mul_assoc]
      _ = g u * (evalStep G U s * pathHolonomy G U rest) * (g v)⁻¹ := by
              simp [mul_assoc]

/-- Every finite path holonomy is a measurable map `GaugeCfg G → SU2`. -/
theorem pathHolonomy_measurable (G : LatticeGraph) (γ : List (OrientedEdge G)) :
    Measurable (fun U : GaugeCfg G => pathHolonomy G U γ) := by
  induction γ with
  | nil =>
    simp only [pathHolonomy]
    exact measurable_const
  | cons s rest ih =>
    exact SU2.measurable_mul_of (evalStep_measurable G s) ih

/-- Normalized Wilson loop observable `W_C(U) = (1 / 2) ReTr(U(C))` along a loop `C`. -/
def wilsonLoop (G : LatticeGraph) (C : List (OrientedEdge G)) (U : GaugeCfg G) : ℝ :=
  SU2.halfTr (pathHolonomy G U C)

/-- **Wilson-Loop Gauge Invariance:**
    For any closed loop `IsPath G v v C` (in particular any plaquette), `wilsonLoop G C`
    is strictly invariant under arbitrary local gauge transformations `g : G.V → SU2`. -/
theorem wilsonLoop_gauge_invariant (G : LatticeGraph) {v : G.V}
    {C : List (OrientedEdge G)} (hC : IsPath G v v C)
    (g : G.V → SU2) (U : GaugeCfg G) :
    wilsonLoop G C (gaugeTransform G g U) = wilsonLoop G C U := by
  unfold wilsonLoop
  rw [pathHolonomy_gauge_covariant G hC g U, SU2.halfTr_conj]

theorem wilsonLoop_measurable (G : LatticeGraph) (C : List (OrientedEdge G)) :
    Measurable (wilsonLoop G C) :=
  SU2.measurable_halfTr.comp (pathHolonomy_measurable G C)

theorem abs_wilsonLoop_le_one (G : LatticeGraph) (C : List (OrientedEdge G)) (U : GaugeCfg G) :
    |wilsonLoop G C U| ≤ 1 :=
  SU2.abs_halfTr_le_one (pathHolonomy G U C)

-- ============================================================================
-- Section 3: Concrete Gauge-Covariant Blocking Transformation & 4D Witness
-- ============================================================================

/-- A concrete gauge-covariant blocking scheme from fine lattice `G_fine` to coarse
    lattice `G_coarse`: each coarse site embeds into a fine site `embedSite`, and each
    coarse link `e` is assigned a valid fine path `path e` from `embedSite (src e)` to
    `embedSite (tgt e)`. -/
structure BlockingScheme (G_fine G_coarse : LatticeGraph) where
  embedSite : G_coarse.V → G_fine.V
  path : G_coarse.E → List (OrientedEdge G_fine)
  path_valid : ∀ e : G_coarse.E,
    IsPath G_fine (embedSite (G_coarse.src e)) (embedSite (G_coarse.tgt e)) (path e)

/-- Concrete gauge-covariant blocking transformation
    `B : (G_fine.E → SU2) → (G_coarse.E → SU2)` mapping each coarse link `e` to the
    ordered fine-link path product `pathHolonomy G_fine U (S.path e)`. -/
def blockMap {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) (U : GaugeCfg G_fine) : GaugeCfg G_coarse :=
  fun e => pathHolonomy G_fine U (S.path e)

/-- **Exact Path-Product Gauge Covariance of `blockMap` (Čech holonomy covariance):**
    For any fine gauge transformation `g : G_fine.V → SU2`, fine configuration `U`,
    and coarse link `e`,
    `blockMap S (gaugeTransform G_fine g U) e = g (embedSite (src e)) * blockMap S U e * (g (embedSite (tgt e)))⁻¹`. -/
theorem blockMap_gauge_covariant {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse)
    (g : G_fine.V → SU2) (U : GaugeCfg G_fine) (e : G_coarse.E) :
    blockMap S (gaugeTransform G_fine g U) e =
      g (S.embedSite (G_coarse.src e)) * blockMap S U e *
        (g (S.embedSite (G_coarse.tgt e)))⁻¹ := by
  exact pathHolonomy_gauge_covariant G_fine (S.path_valid e) g U

/-- Configuration-space commutation law between `blockMap S` and local gauge
    transformations: `B ∘ gaugeActFine g = gaugeActCoarse (g ∘ embedSite) ∘ B`. -/
theorem blockMap_comp_gaugeTransform {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) (g : G_fine.V → SU2) :
    blockMap S ∘ gaugeTransform G_fine g =
      gaugeTransform G_coarse (g ∘ S.embedSite) ∘ blockMap S := by
  funext U e
  exact blockMap_gauge_covariant S g U e

/-- Every concrete path-product blocking map `blockMap S` is measurable. -/
theorem blockMap_measurable {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) :
    Measurable (blockMap S) :=
  measurable_pi_lambda _ (fun e => pathHolonomy_measurable G_fine (S.path e))

/-- Any closed coarse Wilson loop evaluated on the blocked configuration `blockMap S U`
    is strictly invariant under all fine gauge transformations `g : G_fine.V → SU2`. -/
theorem coarse_wilsonLoop_fine_gauge_invariant {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) {v : G_coarse.V}
    {C : List (OrientedEdge G_coarse)} (hC : IsPath G_coarse v v C)
    (g : G_fine.V → SU2) (U : GaugeCfg G_fine) :
    wilsonLoop G_coarse C (blockMap S (gaugeTransform G_fine g U)) =
      wilsonLoop G_coarse C (blockMap S U) := by
  have hcov : blockMap S (gaugeTransform G_fine g U) =
      gaugeTransform G_coarse (g ∘ S.embedSite) (blockMap S U) :=
    congrFun (blockMap_comp_gaugeTransform S g) U
  rw [hcov]
  exact wilsonLoop_gauge_invariant G_coarse hC (g ∘ S.embedSite) (blockMap S U)

/-- Concrete 4D hypercubic lattice `ℤ⁴` with positively oriented unit links `(x, μ)`. -/
def hypercubic4D : LatticeGraph where
  V := Fin 4 → ℤ
  E := (Fin 4 → ℤ) × Fin 4
  src := fun e => e.1
  tgt := fun e => Function.update e.1 e.2 (e.1 e.2 + 1)

/-- Ordered `n`-step axial fine path starting at `x₀` in direction `μ` on `ℤ⁴`. -/
def axialSteps4D : ℕ → (Fin 4 → ℤ) → Fin 4 → List (OrientedEdge hypercubic4D)
  | 0, _, _ => []
  | n + 1, x₀, μ =>
      ⟨(x₀, μ), false⟩ :: axialSteps4D n (Function.update x₀ μ (x₀ μ + 1)) μ

/-- Exact endpoint validity of the `n`-step axial path on `ℤ⁴`. -/
theorem axialSteps4D_isPath (n : ℕ) (x₀ : Fin 4 → ℤ) (μ : Fin 4) :
    IsPath hypercubic4D x₀ (Function.update x₀ μ (x₀ μ + (n : ℤ))) (axialSteps4D n x₀ μ) := by
  induction n generalizing x₀ with
  | zero =>
    have hupd : Function.update x₀ μ (x₀ μ + ((0 : ℕ) : ℤ)) = x₀ := by
      funext ν
      by_cases h : ν = μ
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hupd]
    exact @IsPath.nil hypercubic4D x₀
  | succ n ih =>
    let x₁ : Fin 4 → ℤ := Function.update x₀ μ (x₀ μ + 1)
    have hnext := ih x₁
    have hupd : Function.update x₁ μ (x₁ μ + (n : ℤ)) =
        Function.update x₀ μ (x₀ μ + ((n + 1 : ℕ) : ℤ)) := by
      funext ν
      by_cases h : ν = μ
      · subst h
        simp [x₁]
        omega
      · simp [x₁, Function.update_of_ne h]
    rw [hupd] at hnext
    exact IsPath.cons (u := x₀) (w := x₁) ⟨(x₀, μ), false⟩ (axialSteps4D n x₁ μ) rfl rfl hnext

/-- Concrete factor-`L` axial gauge-covariant blocking scheme on the 4D hypercubic
    lattice `ℤ⁴` (`L = 2` gives standard dyadic 4D blocking). -/
def hypercubic4D_axialBlocking (L : ℕ) : BlockingScheme hypercubic4D hypercubic4D where
  embedSite := fun x ν => (L : ℤ) * x ν
  path := fun e => axialSteps4D L (fun ν => (L : ℤ) * e.1 ν) e.2
  path_valid := fun e => by
    have hp := axialSteps4D_isPath L (fun ν => (L : ℤ) * e.1 ν) e.2
    have hend :
        Function.update (fun ν => (L : ℤ) * e.1 ν) e.2 ((L : ℤ) * e.1 e.2 + (L : ℤ)) =
          (fun ν => (L : ℤ) * Function.update e.1 e.2 (e.1 e.2 + 1) ν) := by
      funext ν
      by_cases h : ν = e.2
      · subst h
        simp
        ring
      · simp [Function.update_of_ne h]
    simpa [hypercubic4D, hend] using hp

-- ============================================================================
-- Section 4: Pushforward Blocked RG Measure `μ^{(k+1)} = B_{k*} μ^{(k)}`
-- ============================================================================

section GeneralPushforward

variable {FineCfg CoarseCfg NextCfg : Type*}
  [MeasurableSpace FineCfg] [MeasurableSpace CoarseCfg] [MeasurableSpace NextCfg]

/-- **Pushforward Blocked RG Measure:**
    Given a blocking map `B : FineCfg → CoarseCfg` and a fine measure `μ : Measure FineCfg`,
    the blocked measure is the Mathlib pushforward `μ^{(k+1)} = B_* μ^{(k)} = μ.map B`. -/
noncomputable def blockedMeasure (B : FineCfg → CoarseCfg) (μ : Measure FineCfg) :
    Measure CoarseCfg :=
  μ.map B

/-- Pushforward blocking preserves probability normalization. -/
theorem blockedMeasure_isProbabilityMeasure (B : FineCfg → CoarseCfg) (μ : Measure FineCfg)
    [IsProbabilityMeasure μ] (hB : AEMeasurable B μ) :
    IsProbabilityMeasure (blockedMeasure B μ) :=
  Measure.isProbabilityMeasure_map hB

/-- **Strict Coarse Gauge Invariance of the Pushforward Blocked RG Measure:**
    If the fine measure `μ` is invariant under `gaugeActFine` (`μ.map gaugeActFine = μ`)
    and `B` is gauge-covariant (`B ∘ gaugeActFine = gaugeActCoarse ∘ B`), then the
    blocked measure `B_* μ` is strictly invariant under `gaugeActCoarse`. -/
theorem blockedMeasure_gauge_invariant
    (B : FineCfg → CoarseCfg) (μ : Measure FineCfg)
    (gaugeActFine : FineCfg → FineCfg) (gaugeActCoarse : CoarseCfg → CoarseCfg)
    (hB : Measurable B)
    (hFine : Measurable gaugeActFine)
    (hCoarse : Measurable gaugeActCoarse)
    (hCov : B ∘ gaugeActFine = gaugeActCoarse ∘ B)
    (hμ : μ.map gaugeActFine = μ) :
    (blockedMeasure B μ).map gaugeActCoarse = blockedMeasure B μ := by
  unfold blockedMeasure
  rw [Measure.map_map hCoarse hB, ← hCov, ← Measure.map_map hB hFine, hμ]

/-- **Exact Observable Expectation Change-of-Variables Identity:**
    For any strongly measurable coarse observable `F : CoarseCfg → E` (in particular
    any coarse Wilson loop), expectations under the blocked measure `B_* μ` equal
    expectations of the pulled-back observable `F ∘ B` under `μ`. -/
theorem blockedMeasure_observable_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : FineCfg → CoarseCfg) (μ : Measure FineCfg) (F : CoarseCfg → E)
    (hB : AEMeasurable B μ)
    (hF : AEStronglyMeasurable F (blockedMeasure B μ)) :
    ∫ U', F U' ∂(blockedMeasure B μ) = ∫ U, F (B U) ∂μ :=
  integral_map hB hF

/-- **Iterated Multiscale Blocking Composition (Measurable Form):**
    Two successive RG pushforwards compose functorially:
    `B₂_* (B₁_* μ) = (B₂ ∘ B₁)_* μ`. -/
theorem blockedMeasure_comp
    (B₁ : FineCfg → CoarseCfg) (B₂ : CoarseCfg → NextCfg) (μ : Measure FineCfg)
    (hB₁ : Measurable B₁) (hB₂ : Measurable B₂) :
    blockedMeasure B₂ (blockedMeasure B₁ μ) = blockedMeasure (B₂ ∘ B₁) μ :=
  Measure.map_map hB₂ hB₁

/-- **Iterated Multiscale Blocking Composition (AE-Measurable Form):** -/
theorem blockedMeasure_comp_ae
    (B₁ : FineCfg → CoarseCfg) (B₂ : CoarseCfg → NextCfg) (μ : Measure FineCfg)
    (hB₁ : AEMeasurable B₁ μ) (hB₂ : AEMeasurable B₂ (blockedMeasure B₁ μ)) :
    blockedMeasure B₂ (blockedMeasure B₁ μ) = blockedMeasure (B₂ ∘ B₁) μ :=
  AEMeasurable.map_map_of_aemeasurable hB₂ hB₁

end GeneralPushforward

-- ============================================================================
-- Section 5: Unconditional SU(2) Instantiation & k-Scale RG Tower
-- ============================================================================

/-- Probability preservation for concrete `SU(2)` path-product blocking
    (no external measurability side-hypotheses required). -/
theorem su2_blockedMeasure_isProbabilityMeasure {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) (μ : Measure (GaugeCfg G_fine))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (blockedMeasure (blockMap S) μ) :=
  blockedMeasure_isProbabilityMeasure (blockMap S) μ (blockMap_measurable S).aemeasurable

/-- Strict coarse gauge invariance of `blockedMeasure (blockMap S) μ` for any
    fine-gauge-invariant `SU(2)` lattice measure `μ` (such as the finite-volume
    4D `SU(2)` Wilson measure). -/
theorem su2_blockedMeasure_gauge_invariant {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) (μ : Measure (GaugeCfg G_fine))
    (g : G_fine.V → SU2)
    (hμ : μ.map (gaugeTransform G_fine g) = μ) :
    (blockedMeasure (blockMap S) μ).map (gaugeTransform G_coarse (g ∘ S.embedSite)) =
      blockedMeasure (blockMap S) μ :=
  blockedMeasure_gauge_invariant
    (blockMap S) μ (gaugeTransform G_fine g) (gaugeTransform G_coarse (g ∘ S.embedSite))
    (blockMap_measurable S)
    (gaugeTransform_measurable G_fine g)
    (gaugeTransform_measurable G_coarse (g ∘ S.embedSite))
    (blockMap_comp_gaugeTransform S g)
    hμ

/-- Exact Wilson-loop expectation identity under the `SU(2)` pushforward blocked RG measure:
    `∫ U', wilsonLoop G_coarse C U' ∂(B_* μ) = ∫ U, wilsonLoop G_coarse C (B U) ∂μ`. -/
theorem su2_blockedMeasure_wilsonLoop_eq {G_fine G_coarse : LatticeGraph}
    (S : BlockingScheme G_fine G_coarse) (μ : Measure (GaugeCfg G_fine))
    (C : List (OrientedEdge G_coarse)) :
    ∫ U', wilsonLoop G_coarse C U' ∂(blockedMeasure (blockMap S) μ) =
      ∫ U, wilsonLoop G_coarse C (blockMap S U) ∂μ :=
  blockedMeasure_observable_eq (blockMap S) μ (wilsonLoop G_coarse C)
    (blockMap_measurable S).aemeasurable
    (wilsonLoop_measurable G_coarse C).aestronglyMeasurable

/-- Functorial two-scale composition of concrete `SU(2)` path-product blocking pushforwards. -/
theorem su2_blockedMeasure_comp {G₀ G₁ G₂ : LatticeGraph}
    (S₁ : BlockingScheme G₀ G₁) (S₂ : BlockingScheme G₁ G₂)
    (μ : Measure (GaugeCfg G₀)) :
    blockedMeasure (blockMap S₂) (blockedMeasure (blockMap S₁) μ) =
      blockedMeasure (blockMap S₂ ∘ blockMap S₁) μ :=
  blockedMeasure_comp (blockMap S₁) (blockMap S₂) μ
    (blockMap_measurable S₁) (blockMap_measurable S₂)

/-- Iterated `k`-scale blocked RG measure tower `μ^{(k+1)} = (blockMap (S k))_* μ^{(k)}`
    along an arbitrary multiscale sequence of lattices `G : ℕ → LatticeGraph`. -/
noncomputable def su2_iteratedBlockedMeasure
    (G : ℕ → LatticeGraph) (S : ∀ k, BlockingScheme (G k) (G (k + 1)))
    (μ₀ : Measure (GaugeCfg (G 0))) : ∀ k, Measure (GaugeCfg (G k))
  | 0 => μ₀
  | k + 1 => blockedMeasure (blockMap (S k)) (su2_iteratedBlockedMeasure G S μ₀ k)

/-- Induced scale-`k` gauge transformation obtained by restricting a bare UV gauge
    transformation `g₀ : (G 0).V → SU2` through `k` site embeddings. -/
def restrictedGauge
    (G : ℕ → LatticeGraph) (S : ∀ k, BlockingScheme (G k) (G (k + 1)))
    (g₀ : (G 0).V → SU2) : ∀ k, (G k).V → SU2
  | 0 => g₀
  | k + 1 => restrictedGauge G S g₀ k ∘ (S k).embedSite

/-- Every scale-`k` measure `μ^{(k)}` in the iterated `SU(2)` RG tower is a probability
    measure whenever the bare UV measure `μ₀` is a probability measure. -/
theorem su2_iteratedBlockedMeasure_isProbabilityMeasure
    (G : ℕ → LatticeGraph) (S : ∀ k, BlockingScheme (G k) (G (k + 1)))
    (μ₀ : Measure (GaugeCfg (G 0))) [IsProbabilityMeasure μ₀] :
    ∀ k, IsProbabilityMeasure (su2_iteratedBlockedMeasure G S μ₀ k)
  | 0 => by simpa [su2_iteratedBlockedMeasure]
  | k + 1 => by
      haveI := su2_iteratedBlockedMeasure_isProbabilityMeasure G S μ₀ k
      exact su2_blockedMeasure_isProbabilityMeasure (S k) _

/-- Every scale-`k` measure `μ^{(k)}` in the iterated `SU(2)` RG tower is strictly
    invariant under the restricted scale-`k` gauge transformation whenever the bare
    UV measure `μ₀` is invariant under `g₀`. -/
theorem su2_iteratedBlockedMeasure_gauge_invariant
    (G : ℕ → LatticeGraph) (S : ∀ k, BlockingScheme (G k) (G (k + 1)))
    (μ₀ : Measure (GaugeCfg (G 0))) (g₀ : (G 0).V → SU2)
    (hμ₀ : μ₀.map (gaugeTransform (G 0) g₀) = μ₀) :
    ∀ k, (su2_iteratedBlockedMeasure G S μ₀ k).map
        (gaugeTransform (G k) (restrictedGauge G S g₀ k)) =
      su2_iteratedBlockedMeasure G S μ₀ k
  | 0 => hμ₀
  | k + 1 =>
      su2_blockedMeasure_gauge_invariant (S k) (su2_iteratedBlockedMeasure G S μ₀ k)
        (restrictedGauge G S g₀ k)
        (su2_iteratedBlockedMeasure_gauge_invariant G S μ₀ g₀ hμ₀ k)

end MathIR.YM.GaugeCovariantBlockingMeasure

-- ============================================================================
-- Axiom Audit
-- ============================================================================

#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.SU2.halfTr_conj
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.blockMap_gauge_covariant
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.wilsonLoop_gauge_invariant
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.blockedMeasure_isProbabilityMeasure
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.blockedMeasure_gauge_invariant
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.blockedMeasure_observable_eq
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.blockedMeasure_comp
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.su2_blockedMeasure_gauge_invariant
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.su2_blockedMeasure_wilsonLoop_eq
#print axioms MathIR.YM.GaugeCovariantBlockingMeasure.su2_iteratedBlockedMeasure_gauge_invariant
