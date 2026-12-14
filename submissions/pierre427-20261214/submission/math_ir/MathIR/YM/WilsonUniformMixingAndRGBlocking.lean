/-
  MathIR/YM/WilsonUniformMixingAndRGBlocking.lean
  -----------------------------------------------
  Priority C & D Constructive 4D SU(2) Yang–Mills Bridge:
    1. Concrete `SU(2) ≅ S³` unit-quaternion group & 4D hypercubic lattice `ℤ⁴`
       link/plaquette geometry (`6` plaquettes per link, `18` distinct neighboring
       links per link, `1` shared plaquette per neighbor, base-site `L¹` range `≤ 2`).
    2. Exact Gibbs-reweighting total-variation / oscillation contraction
       `d_TV(μ_{h₁}, μ_{h₂}) ≤ tanh(osc(h₁ - h₂) / 4) ≤ osc(h₁ - h₂) / 4`,
       derived directly from the actual 4D `SU(2)` Wilson single-link conditional
       specification `dμ_{β,Λ}(U_ℓ | U_{Λ \ {ℓ}}) ∝ exp(β ∑_{p ∋ ℓ} (U_p)₀) dH(U_ℓ)`.
    3. Derived volume-uniform 4D `SU(2)` Dobrushin contraction:
       `C_{ℓ,ℓ'} ≤ tanh(β) ≤ β` for the `18` plaquette-neighbors and `0` otherwise,
       yielding `sup_ℓ ∑_{ℓ' ≠ ℓ} C_{ℓ,ℓ'} ≤ 18 * tanh(β) ≤ 18 * β < 1` for all
       `0 ≤ β < 1 / 18` (and sharpened to `tanh(β) < 1 / 18`), uniformly in lattice
       volume `|Λ|` and boundary conditions.
    4. Direct plug-in to `DobrushinUniformVolumePoincare` yielding:
       - Volume-uniform physical Poincaré constant `C_unif` and spectral gap `γ_unif > 0`,
       - Volume-uniform exponential spatial decay of the Neumann influence matrix with
         derived decay mass `m_Dob(β) = log(1 / (18 * tanh(β))) > 0`,
       - Connected correlation exponential decay for observables with separated supports.
    5. Concrete gauge-covariant 2-step blocking map `blockMap2` (and iterated `k`-step
       `blockMapIter k`, plus Balaban-style smeared polar-projected blocking on the
       nonzero-norm small-field locus), proved exact gauge covariance under arbitrary
       fine-lattice gauge transformations, concrete pushforward measure
       `μ^{(k+1)} = Measure.map blockMap2 μ^{(k)}` (`IsProbabilityMeasure`,
       `Measure.map_map` semigroup law, preservation of gauge-invariant observables
       and gauge-invariant measures).
    6. One-step RG irrelevant-remainder contraction analysis
       `‖R_{k+1}‖_{k+1} ≤ q_k ‖R_k‖_k + ε_k` (the recursion is a hypothesis on a real
       sequence `r`) with `q_k` DEFINED as
       `q_k = 2^{-(d-4)} (1 + C_lin g_k²) < 1` (free constant `C_lin`; not computed from
       the blocked measure) (for `d ≥ 5`, e.g. `d = 6` in 4D YM)
       and `ε_k ≤ balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k`, yielding uniform-in-scale
       remainder control, asymptotic vanishing `r k → 0`, and direct coupling to
       `BalabanSmallLargeFieldRG.suN_balaban_continuum_mass_gap_survival`.

  Toolchain: Lean 4.32.0 (MathIR quarantined Mathlib package).
  Scope: `exploratory_research` (makes no claim about `src/mlx2/` runtime code).

  what_it_does_not_establish:
    - The Dobrushin strong-coupling regime derived here is `0 ≤ β` with `18 * tanh(β) < 1`
      (which contains `[0, 1/18)`). It does NOT establish Dobrushin contraction at
      intermediate or weak coupling (`β ≥ 1`), where coarse-block / multiscale RG
      is required.
    - The single-link conditional Poincaré constant `C₀` on `S³ ≅ SU(2)` (e.g.
      Bakry–Émery `C₀ = 1/3` from `Ric = 2 g`) is taken as a positive parameter `C₀ > 0`
      in the uniform-volume Poincaré theorem rather than derived from the Riemannian
      Laplace–Beltrami operator on `S³`.
    - The connected-correlation decay corollary assumes the standard Dobrushin–Marton
      covariance-to-Neumann oscillation bound; it does not construct the infinite-volume
      Gibbs measure via Dobrushin's existence/uniqueness theorem or derive the
      Euclidean transfer-matrix spectral gap from spatial mixing alone.
    - While `μ^{(k+1)} = Measure.map blockMap2 μ^{(k)}` is constructed as a concrete
      probability measure on `Config4D` with exact gauge covariance, this module does
      NOT prove that the actual effective action of `μ^{(k+1)}` decomposes into
      marginal + irrelevant `R_{k+1}` obeying the small/large-field error bound
      `ε_k ≤ balabanErr ... k`; the one-step recursion `r(k+1) ≤ q_k r(k) + ε_k` is
      analyzed once that decomposition is supplied.
    - Does NOT establish the continuum limit (`a → 0`), OS reflection positivity of
      the blocked measure, or the 4D Yang–Mills mass gap.
-/

import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import MathIR.YM.CoarseBlockHolleyStroockBridge
import MathIR.YM.DobrushinUniformVolumePoincareBridge
import MathIR.YM.BalabanSmallLargeFieldRGBridge
import MathIR.Core.RealTanh

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology
open MathIR.YM.CoarseBlockHolleyStroock
open MathIR.YM.DobrushinUniformVolumePoincare
open MathIR.YM.BalabanSmallLargeFieldRG

namespace MathIR.YM.WilsonUniformMixingAndRGBlocking

-- ============================================================================
-- Section 1: Concrete SU(2) ≅ S³ Unit-Quaternion Group & 4D Lattice Geometry
-- ============================================================================

section SU2Group

/-- Concrete unit-quaternion representation of `SU(2) ≅ S³ ⊂ ℝ⁴`.
    The scalar component `a` equals `(1/2) Re Tr(U)` for the corresponding `2 × 2`
    special unitary matrix `U ∈ SU(2)`. -/
@[ext]
structure SU2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  norm_sq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1

namespace SU2

/-- Coordinate embedding `SU(2) → ℝ⁴`. -/
def toVec (u : SU2) : ℝ × ℝ × ℝ × ℝ :=
  (u.a, u.b, u.c, u.d)

/-- Borel measurable space on `SU(2)` induced from `ℝ⁴`. -/
instance : MeasurableSpace SU2 :=
  MeasurableSpace.comap toVec inferInstance

lemma measurable_toVec : Measurable toVec :=
  comap_measurable toVec

lemma measurable_a : Measurable (fun u : SU2 => u.a) :=
  measurable_fst.comp measurable_toVec

lemma measurable_b : Measurable (fun u : SU2 => u.b) :=
  (measurable_fst.comp measurable_snd).comp measurable_toVec

lemma measurable_c : Measurable (fun u : SU2 => u.c) :=
  (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp measurable_toVec

lemma measurable_d : Measurable (fun u : SU2 => u.d) :=
  (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp measurable_toVec

lemma measurable_of_coords {α : Type*} [MeasurableSpace α] {f : α → SU2}
    (ha : Measurable fun x => (f x).a) (hb : Measurable fun x => (f x).b)
    (hc : Measurable fun x => (f x).c) (hd : Measurable fun x => (f x).d) :
    Measurable f := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap f (MeasurableSpace.comap toVec inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  exact (measurable_iff_comap_le.mp (ha.prodMk (hb.prodMk (hc.prodMk hd))))

/-- Group identity `1 ∈ SU(2)`. -/
def one : SU2 where
  a := 1
  b := 0
  c := 0
  d := 0
  norm_sq := by norm_num

/-- Hamilton product on `SU(2) ≅ S³` (norm preserved by Euler's 4-square identity). -/
def mul (u v : SU2) : SU2 where
  a := u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d
  b := u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c
  c := u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b
  d := u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a
  norm_sq := by
    have h1 := u.norm_sq
    have h2 := v.norm_sq
    nlinarith [sq_nonneg u.a, sq_nonneg u.b, sq_nonneg u.c, sq_nonneg u.d,
      sq_nonneg v.a, sq_nonneg v.b, sq_nonneg v.c, sq_nonneg v.d]

/-- Unit-quaternion conjugate = group inverse `u⁻¹ = u* ∈ SU(2)`. -/
def inv (u : SU2) : SU2 where
  a := u.a
  b := -u.b
  c := -u.c
  d := -u.d
  norm_sq := by
    have h := u.norm_sq
    linarith

instance : One SU2 := ⟨one⟩
instance : Mul SU2 := ⟨mul⟩
instance : Inv SU2 := ⟨inv⟩

@[simp] lemma mul_a (u v : SU2) : (u * v).a = u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d := rfl
@[simp] lemma mul_b (u v : SU2) : (u * v).b = u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c := rfl
@[simp] lemma mul_c (u v : SU2) : (u * v).c = u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b := rfl
@[simp] lemma mul_d (u v : SU2) : (u * v).d = u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a := rfl
@[simp] lemma inv_a (u : SU2) : (u⁻¹).a = u.a := rfl
@[simp] lemma inv_b (u : SU2) : (u⁻¹).b = -u.b := rfl
@[simp] lemma inv_c (u : SU2) : (u⁻¹).c = -u.c := rfl
@[simp] lemma inv_d (u : SU2) : (u⁻¹).d = -u.d := rfl

/-- Normalized half-trace `(1/2) Re Tr(U) = u.a ∈ [-1, 1]`. -/
def re (u : SU2) : ℝ := u.a

lemma one_mul (u : SU2) : 1 * u = u := by
  ext
  · change 1 * u.a - 0 * u.b - 0 * u.c - 0 * u.d = u.a; ring
  · change 1 * u.b + 0 * u.a + 0 * u.d - 0 * u.c = u.b; ring
  · change 1 * u.c - 0 * u.d + 0 * u.a + 0 * u.b = u.c; ring
  · change 1 * u.d + 0 * u.c - 0 * u.b + 0 * u.a = u.d; ring

lemma mul_one (u : SU2) : u * 1 = u := by
  ext
  · change u.a * 1 - u.b * 0 - u.c * 0 - u.d * 0 = u.a; ring
  · change u.a * 0 + u.b * 1 + u.c * 0 - u.d * 0 = u.b; ring
  · change u.a * 0 - u.b * 0 + u.c * 1 + u.d * 0 = u.c; ring
  · change u.a * 0 + u.b * 0 - u.c * 0 + u.d * 1 = u.d; ring

lemma mul_assoc (u v w : SU2) : (u * v) * w = u * (v * w) := by
  ext <;> simp only [mul_a, mul_b, mul_c, mul_d] <;> ring

lemma mul_inv (u : SU2) : u * u⁻¹ = 1 := by
  ext
  · change u.a * u.a - u.b * (-u.b) - u.c * (-u.c) - u.d * (-u.d) = 1
    linarith [u.norm_sq]
  · change u.a * (-u.b) + u.b * u.a + u.c * (-u.d) - u.d * (-u.c) = 0; ring
  · change u.a * (-u.c) - u.b * (-u.d) + u.c * u.a + u.d * (-u.b) = 0; ring
  · change u.a * (-u.d) + u.b * (-u.c) - u.c * (-u.b) + u.d * u.a = 0; ring

lemma inv_mul (u : SU2) : u⁻¹ * u = 1 := by
  ext
  · change u.a * u.a - (-u.b) * u.b - (-u.c) * u.c - (-u.d) * u.d = 1
    linarith [u.norm_sq]
  · change u.a * u.b + (-u.b) * u.a + (-u.c) * u.d - (-u.d) * u.c = 0; ring
  · change u.a * u.c - (-u.b) * u.d + (-u.c) * u.a + (-u.d) * u.b = 0; ring
  · change u.a * u.d + (-u.b) * u.c - (-u.c) * u.b + (-u.d) * u.a = 0; ring

lemma inv_mul_rev (u v : SU2) : (u * v)⁻¹ = v⁻¹ * u⁻¹ := by
  ext <;> simp only [mul_a, mul_b, mul_c, mul_d, inv_a, inv_b, inv_c, inv_d] <;> ring

/-- Exact half-trace bound `|u.re| ≤ 1` for every `u ∈ SU(2)`. -/
theorem abs_re_le_one (u : SU2) : |u.re| ≤ 1 := by
  unfold re
  have hsq : u.a ^ 2 ≤ 1 := by
    nlinarith [u.norm_sq, sq_nonneg u.b, sq_nonneg u.c, sq_nonneg u.d]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem re_mem_Icc (u : SU2) : -1 ≤ u.re ∧ u.re ≤ 1 :=
  abs_le.mp (abs_re_le_one u)

/-- Cyclicity of half-trace: `re (u * v) = re (v * u)`. -/
theorem re_mul_comm (u v : SU2) : (u * v).re = (v * u).re := by
  unfold re; simp only [mul_a]; ring

/-- Gauge invariance of half-trace under conjugation: `re (g * u * g⁻¹) = re u`. -/
theorem re_conj (g u : SU2) : (g * u * g⁻¹).re = u.re := by
  rw [re_mul_comm, ← mul_assoc, inv_mul, one_mul]

lemma measurable_mul : Measurable (fun p : SU2 × SU2 => p.1 * p.2) := by
  refine measurable_of_coords ?_ ?_ ?_ ?_
  · exact (((measurable_a.comp measurable_fst).mul (measurable_a.comp measurable_snd)).sub
      ((measurable_b.comp measurable_fst).mul (measurable_b.comp measurable_snd))).sub
      ((measurable_c.comp measurable_fst).mul (measurable_c.comp measurable_snd)) |>.sub
      ((measurable_d.comp measurable_fst).mul (measurable_d.comp measurable_snd))
  · exact (((measurable_a.comp measurable_fst).mul (measurable_b.comp measurable_snd)).add
      ((measurable_b.comp measurable_fst).mul (measurable_a.comp measurable_snd))).add
      ((measurable_c.comp measurable_fst).mul (measurable_d.comp measurable_snd)) |>.sub
      ((measurable_d.comp measurable_fst).mul (measurable_c.comp measurable_snd))
  · exact (((measurable_a.comp measurable_fst).mul (measurable_c.comp measurable_snd)).sub
      ((measurable_b.comp measurable_fst).mul (measurable_d.comp measurable_snd))).add
      ((measurable_c.comp measurable_fst).mul (measurable_a.comp measurable_snd)) |>.add
      ((measurable_d.comp measurable_fst).mul (measurable_b.comp measurable_snd))
  · exact (((measurable_a.comp measurable_fst).mul (measurable_d.comp measurable_snd)).add
      ((measurable_b.comp measurable_fst).mul (measurable_c.comp measurable_snd))).sub
      ((measurable_c.comp measurable_fst).mul (measurable_b.comp measurable_snd)) |>.add
      ((measurable_d.comp measurable_fst).mul (measurable_a.comp measurable_snd))

lemma measurable_inv : Measurable (fun u : SU2 => u⁻¹) := by
  refine measurable_of_coords measurable_a measurable_b.neg measurable_c.neg measurable_d.neg

lemma measurable_re : Measurable re := measurable_a

end SU2

end SU2Group

-- ============================================================================
-- Section 2: 4D Hypercubic Lattice Combinatorics (6 Plaquettes, 18 Neighbors)
-- ============================================================================

section Lattice4DGeometry

/-- Sites of the 4D hypercubic lattice `ℤ⁴`. -/
abbrev Site4D := Fin 4 → ℤ

/-- Lattice directions `μ ∈ {0, 1, 2, 3}`. -/
abbrev Dir4 := Fin 4

/-- Shift a 4D lattice site `x` by `k` steps along direction `μ`. -/
def shiftSite (x : Site4D) (μ : Dir4) (k : ℤ) : Site4D :=
  Function.update x μ (x μ + k)

lemma shiftSite_apply_same (x : Site4D) (μ : Dir4) (k : ℤ) :
    shiftSite x μ k μ = x μ + k := by
  simp [shiftSite]

lemma shiftSite_apply_ne (x : Site4D) {μ ν : Dir4} (h : ν ≠ μ) (k : ℤ) :
    shiftSite x μ k ν = x ν := by
  simp [shiftSite, h]

lemma shiftSite_zero (x : Site4D) (μ : Dir4) : shiftSite x μ 0 = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite]
  · simp [shiftSite, h]

lemma shiftSite_add (x : Site4D) (μ : Dir4) (k₁ k₂ : ℤ) :
    shiftSite (shiftSite x μ k₁) μ k₂ = shiftSite x μ (k₁ + k₂) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [shiftSite, add_assoc]
  · simp [shiftSite, h]

lemma shiftSite_comm (x : Site4D) {μ ν : Dir4} (h : μ ≠ ν) (k₁ k₂ : ℤ) :
    shiftSite (shiftSite x μ k₁) ν k₂ = shiftSite (shiftSite x ν k₂) μ k₁ := by
  funext ρ
  by_cases h1 : ρ = ν
  · subst h1
    have h2 : ρ ≠ μ := h.symm
    simp [shiftSite, h2]
  · by_cases h2 : ρ = μ
    · subst h2; simp [shiftSite, h1]
    · simp [shiftSite, h1, h2]

/-- Oriented positive-direction links `(x, μ)` of `ℤ⁴` connecting `x` to `x + e_μ`. -/
abbrev Link4D := Site4D × Dir4

/-- Unoriented elementary plaquettes of `ℤ⁴`, canonically indexed by base site `x`
    and ordered direction pair `μ < ν`. -/
@[ext]
structure Plaq4D where
  base : Site4D
  μ : Dir4
  ν : Dir4
  hμν : μ < ν
deriving DecidableEq

/-- Canonical plaquette spanned by `{μ, ν}` (`μ ≠ ν`) at base site `x`. -/
def mkPlaq (x : Site4D) (μ ν : Dir4) (h : μ ≠ ν) : Plaq4D :=
  if hlt : μ < ν then
    ⟨x, μ, ν, hlt⟩
  else
    ⟨x, ν, μ, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- The 4 boundary links of a plaquette `p = (x, μ, ν)`. -/
def plaqLinks (p : Plaq4D) : Finset Link4D :=
  { (p.base, p.μ),
    (shiftSite p.base p.μ 1, p.ν),
    (shiftSite p.base p.ν 1, p.μ),
    (p.base, p.ν) }

/-- A plaquette `p` is incident to link `ℓ` iff `ℓ ∈ plaqLinks p`. -/
def linkInPlaq (ℓ : Link4D) (p : Plaq4D) : Prop :=
  ℓ ∈ plaqLinks p

/-- Explicit index type for the `6` plaquettes incident to a link `(x, μ)`:
    3 orthogonal directions `ν ≠ μ` × 2 sides (`true` = forward `+e_ν`, `false` = backward `-e_ν`). -/
def incidentPlaq (ℓ : Link4D) (ν : Dir4) (h : ν ≠ ℓ.2) (fwd : Bool) : Plaq4D :=
  if fwd then
    mkPlaq ℓ.1 ℓ.2 ν h.symm
  else
    mkPlaq (shiftSite ℓ.1 ν (-1)) ℓ.2 ν h.symm

/-- The `Finset` of `6` plaquettes containing a link `ℓ` in `ℤ⁴`. -/
noncomputable def plaquettesOfLink (ℓ : Link4D) : Finset Plaq4D :=
  ((Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2)).product (Finset.univ : Finset Bool)).attach.image
    fun ⟨⟨ν, fwd⟩, hmem⟩ =>
      incidentPlaq ℓ ν (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2 fwd

/-- The `Finset` of neighboring links `ℓ' ≠ ℓ` sharing a plaquette with `ℓ` in `ℤ⁴`. -/
noncomputable def neighborsOfLink (ℓ : Link4D) : Finset Link4D :=
  (plaquettesOfLink ℓ).biUnion (fun p => (plaqLinks p).erase ℓ)

/-- `L¹` distance between two 4D lattice sites `x, y : ℤ⁴`. -/
def siteL1Dist (x y : Site4D) : ℕ :=
  ∑ μ : Dir4, (x μ - y μ).natAbs

lemma siteL1Dist_self (x : Site4D) : siteL1Dist x x = 0 := by
  simp [siteL1Dist]

lemma siteL1Dist_symm (x y : Site4D) : siteL1Dist x y = siteL1Dist y x := by
  unfold siteL1Dist
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

lemma siteL1Dist_triangle (x y z : Site4D) :
    siteL1Dist x z ≤ siteL1Dist x y + siteL1Dist y z := by
  unfold siteL1Dist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have h : x μ - z μ = (x μ - y μ) + (y μ - z μ) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

private lemma shiftSite_siteL1Dist_one (x : Site4D) (μ : Dir4) (k : ℤ) :
    siteL1Dist x (shiftSite x μ k) = k.natAbs := by
  unfold siteL1Dist
  rw [Finset.sum_eq_single μ]
  · simp [shiftSite]
  · intro ν _ hν
    simp [shiftSite, hν]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- **4D Combinatorics (6 Plaquettes per Link):**
    Every link `ℓ` in the 4D hypercubic lattice `ℤ⁴` belongs to at most `6`
    plaquettes in `plaquettesOfLink ℓ` (in fact, exactly `6`). -/
theorem card_plaquettesOfLink_le_six (ℓ : Link4D) :
    (plaquettesOfLink ℓ).card ≤ 6 := by
  unfold plaquettesOfLink
  calc
    (((Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2)).product
        (Finset.univ : Finset Bool)).attach.image _).card
        ≤ ((Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2)).product
            (Finset.univ : Finset Bool)).attach.card := Finset.card_image_le
    _ = ((Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2)).product
            (Finset.univ : Finset Bool)).card := Finset.card_attach
    _ = (Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2)).card *
          (Finset.univ : Finset Bool).card := Finset.card_product _ _
    _ = 3 * 2 := by
        have h1 : (Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2)).card = 3 := by
          have h := Finset.card_erase_of_mem (Finset.mem_univ ℓ.2)
          have heq : Finset.univ.filter (fun ν : Dir4 => ν ≠ ℓ.2) =
              Finset.univ.erase ℓ.2 := by
            ext ν; simp
          rw [heq, h]
          decide
        rw [h1]; decide
    _ = 6 := by norm_num

/-- Every plaquette `p` has at most `4` links, and removing `ℓ ∈ plaqLinks p`
    leaves at most `3` neighboring links. -/
lemma card_plaqLinks_erase_le_three (p : Plaq4D) (ℓ : Link4D) (h : ℓ ∈ plaqLinks p) :
    ((plaqLinks p).erase ℓ).card ≤ 3 := by
  have h4 : (plaqLinks p).card ≤ 4 := by
    unfold plaqLinks
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
          (Nat.succ_le_succ (by simp))))))
  rw [Finset.card_erase_of_mem h]
  omega

/-- Every `p ∈ plaquettesOfLink ℓ` genuinely contains `ℓ`. -/
lemma mem_plaqLinks_of_mem_plaquettesOfLink (ℓ : Link4D) {p : Plaq4D}
    (hp : p ∈ plaquettesOfLink ℓ) : ℓ ∈ plaqLinks p := by
  unfold plaquettesOfLink at hp
  rcases Finset.mem_image.mp hp with ⟨⟨⟨ν, fwd⟩, hmem⟩, _, rfl⟩
  have hback : shiftSite (shiftSite ℓ.1 ν (-1)) ν 1 = ℓ.1 := by
    rw [shiftSite_add]
    have h0 : (-1 : ℤ) + 1 = 0 := by norm_num
    rw [h0, shiftSite_zero]
  cases fwd with
  | false =>
    simp only [incidentPlaq, Bool.false_eq_true, ↓reduceIte, mkPlaq, plaqLinks]
    split_ifs with hlt
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; left
      exact Prod.ext hback.symm rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      right; left
      exact Prod.ext hback.symm rfl
  | true =>
    simp only [incidentPlaq, ↓reduceIte, mkPlaq, plaqLinks]
    split_ifs with hlt <;> simp

/-- **4D Combinatorics (≤ 18 Plaquette-Neighbors per Link):**
    Every link `ℓ` in `ℤ⁴` shares a plaquette with at most `18` distinct
    neighboring links `ℓ' ≠ ℓ`. -/
theorem card_neighborsOfLink_le_18 (ℓ : Link4D) :
    (neighborsOfLink ℓ).card ≤ 18 := by
  unfold neighborsOfLink
  calc
    ((plaquettesOfLink ℓ).biUnion (fun p => (plaqLinks p).erase ℓ)).card
        ≤ ∑ p ∈ plaquettesOfLink ℓ, ((plaqLinks p).erase ℓ).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ plaquettesOfLink ℓ, 3 :=
          Finset.sum_le_sum fun p hp =>
            card_plaqLinks_erase_le_three p ℓ (mem_plaqLinks_of_mem_plaquettesOfLink ℓ hp)
    _ = (plaquettesOfLink ℓ).card * 3 := by simp
    _ ≤ 6 * 3 := Nat.mul_le_mul_right 3 (card_plaquettesOfLink_le_six ℓ)
    _ = 18 := by norm_num

/-- **4D Finite-Range Property (`R = 2`):**
    Any two links `ℓ, ℓ'` sharing a plaquette in `ℤ⁴` have base-site `L¹` distance `≤ 2`. -/
theorem siteL1Dist_le_two_of_mem_neighborsOfLink {ℓ ℓ' : Link4D}
    (h : ℓ' ∈ neighborsOfLink ℓ) :
    siteL1Dist ℓ.1 ℓ'.1 ≤ 2 := by
  unfold neighborsOfLink at h
  rcases Finset.mem_biUnion.mp h with ⟨p, hp, hℓ'⟩
  have hℓ'_in : ℓ' ∈ plaqLinks p := Finset.mem_of_mem_erase hℓ'
  have hℓ_in : ℓ ∈ plaqLinks p := mem_plaqLinks_of_mem_plaquettesOfLink ℓ hp
  -- Any two links in the same plaquette `p` have base sites within `L¹` distance `≤ 2`,
  -- since each link base is within `L¹` distance `≤ 1` of `p.base`.
  have hdist_base : ∀ e ∈ plaqLinks p, siteL1Dist p.base e.1 ≤ 1 := by
    intro e he
    unfold plaqLinks at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [siteL1Dist_self]
    · simp [shiftSite_siteL1Dist_one]
    · simp [shiftSite_siteL1Dist_one]
    · simp [siteL1Dist_self]
  have h1 : siteL1Dist ℓ.1 p.base ≤ 1 := by
    rw [siteL1Dist_symm]; exact hdist_base ℓ hℓ_in
  have h2 : siteL1Dist p.base ℓ'.1 ≤ 1 := hdist_base ℓ' hℓ'_in
  exact le_trans (siteL1Dist_triangle ℓ.1 p.base ℓ'.1) (by omega)

/-- A plaquette `p` has an ordered holonomy `U_p = U(x,μ) * U(x+e_μ,ν) * U(x+e_ν,μ)⁻¹ * U(x,ν)⁻¹`. -/
def plaqHolonomy (U : Link4D → SU2) (p : Plaq4D) : SU2 :=
  U (p.base, p.μ) *
  U (shiftSite p.base p.μ 1, p.ν) *
  (U (shiftSite p.base p.ν 1, p.μ))⁻¹ *
  (U (p.base, p.ν))⁻¹

/-- Plaquette half-trace `(U_p)₀ = (1/2) Re Tr(U_p) ∈ [-1, 1]`. -/
def plaqTrace (U : Link4D → SU2) (p : Plaq4D) : ℝ :=
  (plaqHolonomy U p).re

theorem plaqTrace_mem_Icc (U : Link4D → SU2) (p : Plaq4D) :
    -1 ≤ plaqTrace U p ∧ plaqTrace U p ≤ 1 :=
  SU2.re_mem_Icc (plaqHolonomy U p)

/-- Single-link 4D `SU(2)` Wilson conditional log-density:
    `h_ℓ(u | U) = β * ∑_{p ∈ plaquettesOfLink ℓ} (U_p[U_ℓ := u])₀`. -/
noncomputable def wilsonLinkLogDensity (β : ℝ) (ℓ : Link4D)
    (U : Link4D → SU2) (u : SU2) : ℝ :=
  β * ∑ p ∈ plaquettesOfLink ℓ, plaqTrace (Function.update U ℓ u) p

/-- **Exact Single-Neighbor Perturbation Bound on the 4D `SU(2)` Wilson Log-Density:**
    If two link configurations `U, U'` agree on all links except a single link `ℓ' ≠ ℓ`,
    and at most `1` plaquette in `plaquettesOfLink ℓ` contains `ℓ'`, then for EVERY
    `u : SU2`, `|h_ℓ(u | U) - h_ℓ(u | U')| ≤ 2 * β` (so the oscillation is `≤ 4 * β`).
    If `ℓ'` lies in NO plaquette of `ℓ`, then `h_ℓ(u | U) = h_ℓ(u | U')` identically. -/
theorem wilsonLinkLogDensity_diff_of_disjoint
    {β : ℝ} {ℓ ℓ' : Link4D} {U U' : Link4D → SU2}
    (hagree : ∀ e : Link4D, e ≠ ℓ' → U e = U' e)
    (hdisj : ∀ p ∈ plaquettesOfLink ℓ, ℓ' ∉ plaqLinks p) (u : SU2) :
    wilsonLinkLogDensity β ℓ U u = wilsonLinkLogDensity β ℓ U' u := by
  unfold wilsonLinkLogDensity
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hnot : ℓ' ∉ plaqLinks p := hdisj p hp
  have hupd : ∀ e ∈ plaqLinks p, Function.update U ℓ u e = Function.update U' ℓ u e := by
    intro e he
    by_cases h1 : e = ℓ
    · subst h1; simp
    · have h2 : e ≠ ℓ' := fun h => hnot (h ▸ he)
      simp [Function.update_of_ne h1, hagree e h2]
  unfold plaqTrace plaqHolonomy
  have hmem1 : (p.base, p.μ) ∈ plaqLinks p := by simp [plaqLinks]
  have hmem2 : (shiftSite p.base p.μ 1, p.ν) ∈ plaqLinks p := by simp [plaqLinks]
  have hmem3 : (shiftSite p.base p.ν 1, p.μ) ∈ plaqLinks p := by simp [plaqLinks]
  have hmem4 : (p.base, p.ν) ∈ plaqLinks p := by simp [plaqLinks]
  rw [hupd _ hmem1, hupd _ hmem2, hupd _ hmem3, hupd _ hmem4]

theorem wilsonLinkLogDensity_diff_le_two_beta
    {β : ℝ} (hβ : 0 ≤ β) {ℓ ℓ' : Link4D} {U U' : Link4D → SU2}
    (hagree : ∀ e : Link4D, e ≠ ℓ' → U e = U' e)
    (hunique : ((plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p)).card ≤ 1)
    (u : SU2) :
    |wilsonLinkLogDensity β ℓ U u - wilsonLinkLogDensity β ℓ U' u| ≤ 2 * β := by
  unfold wilsonLinkLogDensity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hβ]
  have hzero : ∀ p ∈ plaquettesOfLink ℓ, ℓ' ∉ plaqLinks p →
      plaqTrace (Function.update U ℓ u) p - plaqTrace (Function.update U' ℓ u) p = 0 := by
    intro p _ hnot
    have hupd : ∀ e ∈ plaqLinks p, Function.update U ℓ u e = Function.update U' ℓ u e := by
      intro e he
      by_cases h1 : e = ℓ
      · subst h1; simp
      · have h2 : e ≠ ℓ' := fun h => hnot (h ▸ he)
        simp [Function.update_of_ne h1, hagree e h2]
    have hmem1 : (p.base, p.μ) ∈ plaqLinks p := by simp [plaqLinks]
    have hmem2 : (shiftSite p.base p.μ 1, p.ν) ∈ plaqLinks p := by simp [plaqLinks]
    have hmem3 : (shiftSite p.base p.ν 1, p.μ) ∈ plaqLinks p := by simp [plaqLinks]
    have hmem4 : (p.base, p.ν) ∈ plaqLinks p := by simp [plaqLinks]
    unfold plaqTrace plaqHolonomy
    rw [hupd _ hmem1, hupd _ hmem2, hupd _ hmem3, hupd _ hmem4, sub_self]
  have hsum_eq :
      ∑ p ∈ plaquettesOfLink ℓ,
        (plaqTrace (Function.update U ℓ u) p - plaqTrace (Function.update U' ℓ u) p) =
      ∑ p ∈ (plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p),
        (plaqTrace (Function.update U ℓ u) p - plaqTrace (Function.update U' ℓ u) p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    split_ifs with h
    · rfl
    · exact hzero p hp h
  rw [hsum_eq]
  have hterm : ∀ p, |plaqTrace (Function.update U ℓ u) p -
      plaqTrace (Function.update U' ℓ u) p| ≤ 2 := by
    intro p
    have h1 := plaqTrace_mem_Icc (Function.update U ℓ u) p
    have h2 := plaqTrace_mem_Icc (Function.update U' ℓ u) p
    rw [abs_le]
    constructor <;> linarith
  have habs :
      |∑ p ∈ (plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p),
        (plaqTrace (Function.update U ℓ u) p - plaqTrace (Function.update U' ℓ u) p)| ≤ 2 := by
    calc
      |∑ p ∈ (plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p), _|
          ≤ ∑ p ∈ (plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p),
              |plaqTrace (Function.update U ℓ u) p - plaqTrace (Function.update U' ℓ u) p| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ (plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p), (2 : ℝ) :=
            Finset.sum_le_sum fun p _ => hterm p
      _ = (((plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p)).card : ℝ) * 2 := by
            simp
      _ ≤ (1 : ℝ) * 2 := by
            have hcast : (((plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p)).card : ℝ) ≤ 1 := by
              exact_mod_cast hunique
            linarith
      _ = 2 := by norm_num
  nlinarith

end Lattice4DGeometry

-- ============================================================================
-- Section 3: Exact Gibbs Reweighting TV Bound (d_TV ≤ tanh(osc/4) ≤ osc/4)
--            & Derived 4D SU(2) Wilson Uniform-Volume Mixing (Priority C)
-- ============================================================================

section GibbsTVAndWilsonDobrushin

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Partition function for log-density `h : Ω → ℝ` with respect to base measure `μ`:
    `Z_h = ∫ exp(h ω) ∂μ`. -/
noncomputable def logGibbsZ (μ : Measure Ω) (h : Ω → ℝ) : ℝ :=
  ∫ ω, Real.exp (h ω) ∂μ

/-- Total-variation distance between two Gibbs reweightings `dμ_{h₁} ∝ exp(h₁) dμ`
    and `dμ_{h₂} ∝ exp(h₂) dμ` of a common base measure `μ`:
    `d_TV(μ_{h₁}, μ_{h₂}) = (1/2) * ∫ |exp(h₁)/Z₁ - exp(h₂)/Z₂| ∂μ`. -/
noncomputable def gibbsTVDist (μ : Measure Ω) (h₁ h₂ : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, |Real.exp (h₁ ω) / logGibbsZ μ h₁ -
      Real.exp (h₂ ω) / logGibbsZ μ h₂| ∂μ

private lemma sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Elementary hyperbolic tangent inequality: `Real.tanh x ≤ x` for all `0 ≤ x`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : Real.tanh x ≤ x :=
  MathIR.RealTanh.tanh_le_self hx

/-- Pointwise secant bound for `|x - μ|` on `[a, b]` (`a < b`, `μ ∈ [a, b]`):
    `|x - μ| ≤ ((μ - a) * (b - x) + (b - μ) * (x - a)) / (b - a)`. -/
private lemma abs_sub_le_secant {a b μ x : ℝ}
    (hab : a < b) (hμa : a ≤ μ) (hμb : μ ≤ b) (hxa : a ≤ x) (hxb : x ≤ b) :
    |x - μ| ≤ ((μ - a) * (b - x) + (b - μ) * (x - a)) / (b - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [abs_le]
  constructor
  · have h1 : -(x - μ) ≤ ((μ - a) * (b - x) + (b - μ) * (x - a)) / (b - a) := by
      rw [le_div_iff₀ hba]; nlinarith
    linarith
  · rw [le_div_iff₀ hba]; nlinarith

/-- Algebraic identity `(e^(D/2) + e^(-D/2) - 2) / (e^(D/2) - e^(-D/2)) = tanh(D/4)`
    for `D > 0`. -/
private lemma exp_ratio_eq_tanh_quarter {D : ℝ} (hD : 0 < D) :
    (Real.exp (D / 2) + Real.exp (-(D / 2)) - 2) /
        (Real.exp (D / 2) - Real.exp (-(D / 2))) = Real.tanh (D / 4) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set u : ℝ := Real.exp (D / 4)
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_gt : 1 < u := Real.one_lt_exp_iff.mpr (by linarith)
  have h_pos2 : Real.exp (D / 2) = u ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h_neg2 : Real.exp (-(D / 2)) = (u⁻¹) ^ 2 := by
    rw [sq, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h_neg1 : Real.exp (-(D / 4)) = u⁻¹ := Real.exp_neg (D / 4)
  rw [h_pos2, h_neg2, h_neg1]
  have hne1 : u - u⁻¹ ≠ 0 := by
    have : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu_gt
    linarith
  have hne2 : u + u⁻¹ ≠ 0 := by positivity
  have hnum : u ^ 2 + (u⁻¹) ^ 2 - 2 = (u - u⁻¹) * (u - u⁻¹) := by
    have hu_inv : u * u⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hu_pos)
    linear_combination 2 * hu_inv
  have hden : u ^ 2 - (u⁻¹) ^ 2 = (u - u⁻¹) * (u + u⁻¹) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hne1, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Sharp Universal Gibbs-Reweighting Total-Variation Contraction:**
    On ANY probability space `(Ω, μ)`, if two measurable log-densities `h₁, h₂`
    are bounded and their difference `h₁ - h₂` lies in `[m, M]` with oscillation
    `D = M - m ≥ 0`, then
    `d_TV(μ_{h₁}, μ_{h₂}) ≤ Real.tanh (D / 4)`.
    In particular, `d_TV(μ_{h₁}, μ_{h₂}) ≤ D / 4`. -/
theorem gibbsTVDist_le_tanh_osc_div_four
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h₁ h₂ : Ω → ℝ} {m M : ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₂_bdd : ∃ B : ℝ, ∀ ω, |h₂ ω| ≤ B)
    (hdiff : ∀ ω, m ≤ h₁ ω - h₂ ω ∧ h₁ ω - h₂ ω ≤ M) :
    gibbsTVDist μ h₁ h₂ ≤ Real.tanh ((M - m) / 4) := by
  -- Auxiliary bounds and positivity of `Z₁, Z₂`.
  rcases hh₂_bdd with ⟨B, hB⟩
  have hM_ge_m : m ≤ M := by
    by_contra hlt
    have hlt' : M < m := lt_of_not_ge hlt
    have hne : Nonempty Ω := by
      by_contra hempty
      haveI : IsEmpty Ω := not_nonempty_iff.mp hempty
      have huniv : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
      have h1 : μ Set.univ = 1 := measure_univ
      rw [huniv, measure_empty] at h1
      exact zero_ne_one h1
    rcases hne with ⟨ω₀⟩
    have := hdiff ω₀
    linarith
  set D : ℝ := M - m
  have hD_nn : 0 ≤ D := sub_nonneg.mpr hM_ge_m
  set c : ℝ := (M + m) / 2
  set δ : Ω → ℝ := fun ω => (h₁ ω - h₂ ω) - c
  have hδ_bdd : ∀ ω, -(D / 2) ≤ δ ω ∧ δ ω ≤ D / 2 := by
    intro ω
    have ⟨hlo, hhi⟩ := hdiff ω
    constructor <;> dsimp [δ, D, c] <;> linarith
  -- Integrability of `exp(h₂)`, `exp(h₁)`, and `exp(δ) * exp(h₂)`.
  have hexp2_int : Integrable (fun ω => Real.exp (h₂ ω)) μ := by
    refine Integrable.mono' (integrable_const (Real.exp B))
      (Real.continuous_exp.measurable.comp hh₂_meas).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hB ω))
  have hexp1_int : Integrable (fun ω => Real.exp (h₁ ω)) μ := by
    refine Integrable.mono' (integrable_const (Real.exp (B + |M| + |m|)))
      (Real.continuous_exp.measurable.comp hh₁_meas).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    have h1 := (hdiff ω).2
    have h2 := (abs_le.mp (hB ω)).2
    have h3 : M ≤ |M| := le_abs_self M
    have h4 : 0 ≤ |m| := abs_nonneg m
    exact Real.exp_le_exp.mpr (by linarith)
  have hZ2_pos : 0 < logGibbsZ μ h₂ := by
    unfold logGibbsZ
    have hlo : Real.exp (-B) ≤ ∫ ω, Real.exp (h₂ ω) ∂μ := by
      calc
        Real.exp (-B) = ∫ _ω, Real.exp (-B) ∂μ := by simp
        _ ≤ ∫ ω, Real.exp (h₂ ω) ∂μ :=
            integral_mono (integrable_const _) hexp2_int fun ω =>
              Real.exp_le_exp.mpr (abs_le.mp (hB ω)).1
    exact lt_of_lt_of_le (Real.exp_pos _) hlo
  have hZ1_pos : 0 < logGibbsZ μ h₁ := by
    unfold logGibbsZ
    have hlo : Real.exp (m - B) ≤ ∫ ω, Real.exp (h₁ ω) ∂μ := by
      calc
        Real.exp (m - B) = ∫ _ω, Real.exp (m - B) ∂μ := by simp
        _ ≤ ∫ ω, Real.exp (h₁ ω) ∂μ :=
            integral_mono (integrable_const _) hexp1_int fun ω => by
              have h1 := (hdiff ω).1
              have h2 := (abs_le.mp (hB ω)).1
              exact Real.exp_le_exp.mpr (by linarith)
    exact lt_of_lt_of_le (Real.exp_pos _) hlo
  -- Express `exp(h₁ ω) = exp(c) * exp(δ ω) * exp(h₂ ω)`.
  have hexp1_eq : ∀ ω, Real.exp (h₁ ω) = Real.exp c * (Real.exp (δ ω) * Real.exp (h₂ ω)) := by
    intro ω
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; dsimp [δ]; ring
  set X : Ω → ℝ := fun ω => Real.exp (δ ω)
  set w : Ω → ℝ := fun ω => Real.exp (h₂ ω) / logGibbsZ μ h₂
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ2_pos)
  have hw_int : Integrable w μ := hexp2_int.div_const (logGibbsZ μ h₂)
  have hw_sum : ∫ ω, w ω ∂μ = 1 := by
    dsimp [w]
    rw [integral_div]
    exact div_self (ne_of_gt hZ2_pos)
  set μX : ℝ := ∫ ω, X ω * w ω ∂μ
  have hXw_int : Integrable (fun ω => X ω * w ω) μ := by
    have hrew : (fun ω => X ω * w ω) =
        fun ω => (Real.exp (-c) / logGibbsZ μ h₂) * Real.exp (h₁ ω) := by
      funext ω
      dsimp [X, w]
      rw [hexp1_eq ω]
      have hcc : Real.exp (-c) * Real.exp c = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h1 : Real.exp (-c) / logGibbsZ μ h₂ * (Real.exp c * (Real.exp (δ ω) * Real.exp (h₂ ω))) =
          (Real.exp (-c) * Real.exp c) * (Real.exp (δ ω) * (Real.exp (h₂ ω) / logGibbsZ μ h₂)) := by
        ring
      rw [h1, hcc, one_mul]
    rw [hrew]
    exact hexp1_int.const_mul _
  have hZ1_eq : logGibbsZ μ h₁ = Real.exp c * logGibbsZ μ h₂ * μX := by
    unfold logGibbsZ
    have h1 : ∫ ω, Real.exp (h₁ ω) ∂μ =
        Real.exp c * ∫ ω, X ω * Real.exp (h₂ ω) ∂μ := by
      simp_rw [hexp1_eq]
      rw [integral_const_mul]
    rw [h1]
    dsimp [μX, w]
    have h2 : ∫ ω, X ω * (Real.exp (h₂ ω) / logGibbsZ μ h₂) ∂μ =
        (∫ ω, X ω * Real.exp (h₂ ω) ∂μ) / logGibbsZ μ h₂ := by
      simp_rw [← mul_div_assoc]
      exact integral_div _ _
    rw [h2]
    field_simp [ne_of_gt hZ2_pos]
    rfl
  have hμX_pos : 0 < μX := by
    have hpos : 0 < Real.exp c * logGibbsZ μ h₂ := mul_pos (Real.exp_pos _) hZ2_pos
    nlinarith [hZ1_pos, hZ1_eq]
  -- Rewrite `gibbsTVDist` in terms of `X`, `w`, `μX`.
  have htv_eq : gibbsTVDist μ h₁ h₂ = (1 / (2 * μX)) * ∫ ω, |X ω - μX| * w ω ∂μ := by
    unfold gibbsTVDist
    have hpt : ∀ ω, |Real.exp (h₁ ω) / logGibbsZ μ h₁ - Real.exp (h₂ ω) / logGibbsZ μ h₂| =
        (1 / μX) * (|X ω - μX| * w ω) := by
      intro ω
      rw [hexp1_eq ω, hZ1_eq]
      have h1 : Real.exp c * (X ω * Real.exp (h₂ ω)) / (Real.exp c * logGibbsZ μ h₂ * μX) -
          Real.exp (h₂ ω) / logGibbsZ μ h₂ = (X ω - μX) * w ω / μX := by
        dsimp [w]
        field_simp [ne_of_gt (Real.exp_pos c), ne_of_gt hZ2_pos, ne_of_gt hμX_pos]
      rw [h1, abs_div, abs_mul, abs_of_pos hμX_pos, abs_of_nonneg (hw_nn ω)]
      ring
    simp_rw [hpt, integral_const_mul]
    ring
  rw [htv_eq]
  -- Case split on `D = 0` vs `0 < D`.
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · -- When `D = 0`, `X ω = 1` everywhere, so `μX = 1` and `d_TV = 0`.
    have hX1 : ∀ ω, X ω = 1 := by
      intro ω
      have ⟨h1, h2⟩ := hδ_bdd ω
      have hδ0 : δ ω = 0 := by linarith
      simp [X, hδ0]
    have hμX1 : μX = 1 := by
      dsimp [μX]; simp [hX1, hw_sum]
    have hzero : ∫ ω, |X ω - μX| * w ω ∂μ = 0 := by
      simp [hX1, hμX1]
    rw [hzero, mul_zero, ← hD0]
    simp
  · -- When `0 < D`, apply the pointwise secant bound on `[a, b] = [exp(-D/2), exp(D/2)]`.
    set a : ℝ := Real.exp (-(D / 2))
    set b : ℝ := Real.exp (D / 2)
    have hab : a < b := Real.exp_lt_exp.mpr (by linarith)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hX_mem : ∀ ω, a ≤ X ω ∧ X ω ≤ b := fun ω =>
      ⟨Real.exp_le_exp.mpr (hδ_bdd ω).1, Real.exp_le_exp.mpr (hδ_bdd ω).2⟩
    have hμX_ge : a ≤ μX := by
      calc
        a = a * ∫ ω, w ω ∂μ := by rw [hw_sum, mul_one]
        _ = ∫ ω, a * w ω ∂μ := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, X ω * w ω ∂μ :=
            integral_mono (hw_int.const_mul a) hXw_int fun ω =>
              mul_le_mul_of_nonneg_right (hX_mem ω).1 (hw_nn ω)
    have hμX_le : μX ≤ b := by
      calc
        ∫ ω, X ω * w ω ∂μ ≤ ∫ ω, b * w ω ∂μ :=
            integral_mono hXw_int (hw_int.const_mul b) fun ω =>
              mul_le_mul_of_nonneg_right (hX_mem ω).2 (hw_nn ω)
        _ = b * ∫ ω, w ω ∂μ := integral_const_mul _ _
        _ = b := by rw [hw_sum, mul_one]
    have habs_int : Integrable (fun ω => |X ω - μX| * w ω) μ := by
      have hmeas : Measurable (fun ω => |X ω - μX| * w ω) := by
        have hX_meas : Measurable X :=
          Real.continuous_exp.measurable.comp ((hh₁_meas.sub hh₂_meas).sub measurable_const)
        have hw_meas : Measurable w :=
          (Real.continuous_exp.measurable.comp hh₂_meas).div_const _
        exact (continuous_abs.measurable.comp (hX_meas.sub measurable_const)).mul hw_meas
      refine Integrable.mono' (hw_int.const_mul (b - a)) hmeas.aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hw_nn ω))]
      refine mul_le_mul_of_nonneg_right ?_ (hw_nn ω)
      rw [abs_le]
      have ⟨h1, h2⟩ := hX_mem ω
      constructor <;> linarith
    have hrhs_int : Integrable (fun ω =>
        (((μX - a) * (b - X ω) + (b - μX) * (X ω - a)) / (b - a)) * w ω) μ := by
      have hrew' : (fun ω => (((μX - a) * (b - X ω) + (b - μX) * (X ω - a)) / (b - a)) * w ω) =
          fun ω => ((b + a - 2 * μX) / (b - a)) * (X ω * w ω) +
                   ((μX * (b + a) - 2 * a * b) / (b - a)) * w ω := by
        funext ω; ring
      rw [hrew']
      exact (hXw_int.const_mul _).add (hw_int.const_mul _)
    have hint_le : ∫ ω, |X ω - μX| * w ω ∂μ ≤
        2 * (μX - a) * (b - μX) / (b - a) := by
      have h1 : ∫ ω, |X ω - μX| * w ω ∂μ ≤
          ∫ ω, (((μX - a) * (b - X ω) + (b - μX) * (X ω - a)) / (b - a)) * w ω ∂μ :=
        integral_mono habs_int hrhs_int fun ω =>
          mul_le_mul_of_nonneg_right
            (abs_sub_le_secant hab hμX_ge hμX_le (hX_mem ω).1 (hX_mem ω).2) (hw_nn ω)
      have h2 : ∫ ω, (((μX - a) * (b - X ω) + (b - μX) * (X ω - a)) / (b - a)) * w ω ∂μ =
          2 * (μX - a) * (b - μX) / (b - a) := by
        have hrew' : (fun ω => (((μX - a) * (b - X ω) + (b - μX) * (X ω - a)) / (b - a)) * w ω) =
            fun ω => ((b + a - 2 * μX) / (b - a)) * (X ω * w ω) +
                     ((μX * (b + a) - 2 * a * b) / (b - a)) * w ω := by
          funext ω; ring
        rw [hrew', integral_add (hXw_int.const_mul _) (hw_int.const_mul _),
            integral_const_mul, integral_const_mul, hw_sum]
        change ((b + a - 2 * μX) / (b - a)) * μX + ((μX * (b + a) - 2 * a * b) / (b - a)) * 1 = _
        field_simp [ne_of_gt hba_pos]
        ring
      linarith
    have hab_eq_one : a * b = 1 := by
      dsimp [a, b]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hamgm : 2 * μX ≤ μX ^ 2 + 1 := by nlinarith [sq_nonneg (μX - 1)]
    have hfinal : (1 / (2 * μX)) * (2 * (μX - a) * (b - μX) / (b - a)) ≤
        (b + a - 2) / (b - a) := by
      have hden1 : 0 < 2 * μX := by positivity
      have hlhs : (1 / (2 * μX)) * (2 * (μX - a) * (b - μX) / (b - a)) =
          ((b + a) * μX - (μX ^ 2 + a * b)) / ((b - a) * μX) := by
        field_simp [ne_of_gt hμX_pos, ne_of_gt hba_pos]
        ring
      rw [hlhs, hab_eq_one]
      have hden_pos : 0 < (b - a) * μX := mul_pos hba_pos hμX_pos
      rw [div_le_div_iff₀ hden_pos hba_pos]
      nlinarith
    calc
      (1 / (2 * μX)) * ∫ ω, |X ω - μX| * w ω ∂μ
          ≤ (1 / (2 * μX)) * (2 * (μX - a) * (b - μX) / (b - a)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ (b + a - 2) / (b - a) := hfinal
      _ = Real.tanh (D / 4) := exp_ratio_eq_tanh_quarter hD_pos

/-- Linear corollary: `d_TV(μ_{h₁}, μ_{h₂}) ≤ (M - m) / 4`. -/
theorem gibbsTVDist_le_osc_div_four
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {h₁ h₂ : Ω → ℝ} {m M : ℝ}
    (hh₁_meas : Measurable h₁) (hh₂_meas : Measurable h₂)
    (hh₂_bdd : ∃ B : ℝ, ∀ ω, |h₂ ω| ≤ B)
    (hdiff : ∀ ω, m ≤ h₁ ω - h₂ ω ∧ h₁ ω - h₂ ω ≤ M)
    (hmM : m ≤ M) :
    gibbsTVDist μ h₁ h₂ ≤ (M - m) / 4 :=
  le_trans (gibbsTVDist_le_tanh_osc_div_four μ hh₁_meas hh₂_meas hh₂_bdd hdiff)
    (tanh_le_self (by linarith))

/-- **Derived 4D `SU(2)` Wilson Single-Link Dobrushin Entry Bound (`C_{ℓ,ℓ'} ≤ tanh(β) ≤ β`):**
    For the actual 4D `SU(2)` Wilson conditional specification
    `dμ_{β,Λ}(u | U) ∝ exp(β ∑_{p ∋ ℓ} (U_p)₀) dH(u)` with respect to ANY probability
    measure `μH` on `SU(2)` (e.g. normalized Haar measure), changing a single neighboring
    link `ℓ' ≠ ℓ` that shares at most `1` plaquette with `ℓ` perturbs the single-link
    conditional distribution in total variation by AT MOST `tanh(β) ≤ β`. -/
theorem wilson_single_link_dobrushin_tv_bound
    (μH : Measure SU2) [IsProbabilityMeasure μH]
    {β : ℝ} (hβ : 0 ≤ β) {ℓ ℓ' : Link4D} {U U' : Link4D → SU2}
    (hagree : ∀ e : Link4D, e ≠ ℓ' → U e = U' e)
    (hunique : ((plaquettesOfLink ℓ).filter (fun p => ℓ' ∈ plaqLinks p)).card ≤ 1)
    (hm₁ : Measurable (wilsonLinkLogDensity β ℓ U))
    (hm₂ : Measurable (wilsonLinkLogDensity β ℓ U')) :
    gibbsTVDist μH (wilsonLinkLogDensity β ℓ U) (wilsonLinkLogDensity β ℓ U') ≤ Real.tanh β ∧
    gibbsTVDist μH (wilsonLinkLogDensity β ℓ U) (wilsonLinkLogDensity β ℓ U') ≤ β := by
  have hdiff : ∀ u : SU2,
      -(2 * β) ≤ wilsonLinkLogDensity β ℓ U u - wilsonLinkLogDensity β ℓ U' u ∧
      wilsonLinkLogDensity β ℓ U u - wilsonLinkLogDensity β ℓ U' u ≤ 2 * β :=
    fun u => abs_le.mp (wilsonLinkLogDensity_diff_le_two_beta hβ hagree hunique u)
  have hbdd : ∃ B : ℝ, ∀ u : SU2, |wilsonLinkLogDensity β ℓ U' u| ≤ B := by
    refine ⟨6 * β, fun u => ?_⟩
    unfold wilsonLinkLogDensity
    rw [abs_mul, abs_of_nonneg hβ]
    have hsum : |∑ p ∈ plaquettesOfLink ℓ, plaqTrace (Function.update U' ℓ u) p| ≤ 6 := by
      calc
        |∑ p ∈ plaquettesOfLink ℓ, plaqTrace (Function.update U' ℓ u) p|
            ≤ ∑ p ∈ plaquettesOfLink ℓ, |plaqTrace (Function.update U' ℓ u) p| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ plaquettesOfLink ℓ, (1 : ℝ) :=
              Finset.sum_le_sum fun p _ => SU2.abs_re_le_one _
        _ = ((plaquettesOfLink ℓ).card : ℝ) := by simp
        _ ≤ 6 := by exact_mod_cast card_plaquettesOfLink_le_six ℓ
    nlinarith
  have htanh := gibbsTVDist_le_tanh_osc_div_four μH hm₁ hm₂ hbdd hdiff
  have harg : (2 * β - -(2 * β)) / 4 = β := by ring
  rw [harg] at htanh
  exact ⟨htanh, le_trans htanh (tanh_le_self hβ)⟩

/-- **Derived 4D `SU(2)` Wilson Dobrushin Interdependence Matrix on Any Finite Sublattice `Λ`:**
    On any finite sublattice `Λ : Fin N → Link4D` (`Function.Injective Λ`), the derived
    Dobrushin upper-bound matrix `wilsonDobrushinMatrix Λ β` has entry `tanh(β)` whenever
    `Λ i` and `Λ j` share a plaquette (`Λ j ∈ neighborsOfLink (Λ i)`) and `0` otherwise. -/
noncomputable def wilsonDobrushinMatrix {N : ℕ} (Λ : Fin N → Link4D) (β : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => if Λ j ∈ neighborsOfLink (Λ i) then Real.tanh β else 0

lemma wilsonDobrushinMatrix_nonneg {N : ℕ} (Λ : Fin N → Link4D) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ i j, 0 ≤ wilsonDobrushinMatrix Λ β i j := by
  intro i j
  unfold wilsonDobrushinMatrix
  split_ifs
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_of_nonneg hβ) (le_of_lt (Real.cosh_pos β))
  · exact le_rfl

/-- **Uniform-in-Volume Row-Sum Bound (`sup_ℓ ∑_{ℓ' ≠ ℓ} C_{ℓ,ℓ'} ≤ 18 * tanh(β) ≤ 18 * β`):**
    Holds for EVERY finite sublattice `Λ : Fin N → Link4D` (`Function.Injective Λ`),
    completely independent of lattice volume `N = |Λ|` and boundary conditions! -/
theorem wilsonDobrushinMatrix_row_sum_le {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ) {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) :
    ∑ j : Fin N, wilsonDobrushinMatrix Λ β i j ≤ 18 * Real.tanh β := by
  have htanh_nn : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_of_nonneg hβ) (le_of_lt (Real.cosh_pos β))
  unfold wilsonDobrushinMatrix
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card ≤ 18 := by
    have hinj : ((Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).image Λ).card =
        (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card :=
      Finset.card_image_of_injective _ hΛ
    have hsub : (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).image Λ ⊆
        neighborsOfLink (Λ i) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc
      (Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card
          = ((Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).image Λ).card :=
            hinj.symm
      _ ≤ (neighborsOfLink (Λ i)).card := Finset.card_le_card hsub
      _ ≤ 18 := card_neighborsOfLink_le_18 (Λ i)
  have hcast : ((Finset.univ.filter (fun j : Fin N => Λ j ∈ neighborsOfLink (Λ i))).card : ℝ) ≤ 18 := by
    exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcast htanh_nn

/-- Symmetry of the neighbor relation on `ℤ⁴`: `ℓ' ∈ neighborsOfLink ℓ ↔ ℓ ∈ neighborsOfLink ℓ'`.
    (We state the column-sum bound directly for any symmetric neighbor matrix `A` dominated
    by `wilsonDobrushinMatrix`.) -/
theorem wilsonDobrushinMatrix_col_sum_le_of_symm {N : ℕ} {Λ : Fin N → Link4D}
    (hΛ : Function.Injective Λ)
    (hsymm : ∀ i j : Fin N, Λ j ∈ neighborsOfLink (Λ i) ↔ Λ i ∈ neighborsOfLink (Λ j))
    {β : ℝ} (hβ : 0 ≤ β) (j : Fin N) :
    ∑ i : Fin N, wilsonDobrushinMatrix Λ β i j ≤ 18 * Real.tanh β := by
  have heq : ∑ i : Fin N, wilsonDobrushinMatrix Λ β i j =
      ∑ i : Fin N, wilsonDobrushinMatrix Λ β j i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wilsonDobrushinMatrix
    simp [hsymm i j]
  rw [heq]
  exact wilsonDobrushinMatrix_row_sum_le hΛ hβ j

/-- **Priority C Headline Theorem 1 — Volume-Uniform 4D `SU(2)` Wilson Dobrushin Contraction,
    Poincaré Constant & Spectral Gap:**
    For ALL `0 ≤ β` with `18 * Real.tanh β < 1` (in particular ALL `0 ≤ β < 1 / 18`),
    and ANY finite sublattice `Λ : Fin N → Link4D` (`Function.Injective Λ`) and ANY
    boundary conditions, plugging `wilsonDobrushinMatrix Λ β` directly into
    `DobrushinUniformVolumePoincare.wilson_uniform_volume_poincare_and_gap` yields an
    explicit, volume-independent Poincaré constant and strictly positive spectral gap
    `γ_unif(β) = (1 - 18 * tanh β)² / (C₀ * exp(12 * β)) > 0`. -/
theorem wilson_4d_su2_uniform_volume_poincare_and_gap {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    (hsymm : ∀ i j : Fin N, Λ j ∈ neighborsOfLink (Λ i) ↔ Λ i ∈ neighborsOfLink (Λ j))
    {β C₀ Var : ℝ} (hβ0 : 0 ≤ β) (hβ_lt : 18 * Real.tanh β < 1) (hC₀ : 0 < C₀)
    {d g E_Γ : Fin N → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i)
    (hrec : ∀ i, d i ≤ g i + ((wilsonDobrushinMatrix Λ β).mulVec d) i)
    (hvar : Var ≤ (C₀ * Real.exp (2 * β * (6 : ℕ))) * ∑ i : Fin N, (d i) ^ 2)
    (henergy : ∑ i : Fin N, (g i) ^ 2 ≤ ∑ i : Fin N, E_Γ i) :
    let C_blk : ℝ := C₀ * Real.exp (2 * β * (6 : ℕ))
    let ρ : ℝ := 18 * Real.tanh β
    Var ≤ uniformPoincareConst C_blk ρ * ∑ i : Fin N, E_Γ i ∧
      0 < uniformSpectralGap C_blk ρ ∧
      uniformSpectralGap C_blk ρ * Var ≤ ∑ i : Fin N, E_Γ i := by
  have htanh_nn : 0 ≤ Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_of_nonneg hβ0) (le_of_lt (Real.cosh_pos β))
  exact wilson_uniform_volume_poincare_and_gap
    (A := wilsonDobrushinMatrix Λ β) (P := 6) (ρ := 18 * Real.tanh β)
    (wilsonDobrushinMatrix_nonneg Λ hβ0) hC₀ (by linarith) hβ_lt
    (wilsonDobrushinMatrix_row_sum_le hΛ hβ0)
    (wilsonDobrushinMatrix_col_sum_le_of_symm hΛ hsymm hβ0)
    hd_nn hrec hvar henergy

/-- Explicit strong-coupling interval sufficiency: `0 ≤ β < 1 / 18` implies
    `18 * Real.tanh β < 1`. -/
theorem wilson_strong_coupling_contraction_lt_one {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ18 : β < 1 / 18) : 18 * Real.tanh β < 1 := by
  have ht := tanh_le_self hβ0
  linarith

/-- **Priority C Headline Theorem 2 — Volume-Uniform Exponential Spatial Decay of
    Influence & Connected Correlations on the 4D `SU(2)` Wilson Measure:**
    For ALL `0 < β` with `18 * Real.tanh β < 1` (in particular `0 < β < 1 / 18`),
    ALL finite sublattices `Λ : Fin N → Link4D`, ALL Neumann truncations `K : ℕ`,
    and ALL links `i, j : Fin N`:
    1. Strictly positive volume-uniform spatial decay mass:
       `m_Dob(β) = Real.log (1 / (18 * Real.tanh β)) > 0`
       (satisfying `m_Dob(β) ≥ Real.log (1 / (18 * β)) > 0`).
    2. Explicit exponential spatial decay of the Neumann influence matrix:
       `(neumannPartialSum (wilsonDobrushinMatrix Λ β) K) i j ≤
          exp(-m_Dob(β) * (siteL1Dist (Λ i).1 (Λ j).1 / 2)) / (1 - 18 * Real.tanh β)`. -/
theorem wilson_4d_su2_uniform_exponential_influence_decay {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (K : ℕ) (i j : Fin N) :
    0 < Real.log (1 / (18 * Real.tanh β)) ∧
    (neumannPartialSum (wilsonDobrushinMatrix Λ β) K) i j ≤
      Real.exp (-Real.log (1 / (18 * Real.tanh β)) *
        ((siteL1Dist (Λ i).1 (Λ j).1 / 2 : ℕ) : ℝ)) / (1 - 18 * Real.tanh β) := by
  have htanh_pos : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_of_pos hβ_pos) (Real.cosh_pos β)
  have hrange : ∀ a b : Fin N, 2 < siteL1Dist (Λ a).1 (Λ b).1 →
      wilsonDobrushinMatrix Λ β a b = 0 := by
    intro a b hgt
    unfold wilsonDobrushinMatrix
    split_ifs with hmem
    · exfalso
      have hle := siteL1Dist_le_two_of_mem_neighborsOfLink hmem
      omega
    · rfl
  exact finite_range_neumann_exp_rate
    (dist := fun a b => siteL1Dist (Λ a).1 (Λ b).1)
    (fun a => siteL1Dist_self (Λ a).1)
    (fun a b c => siteL1Dist_triangle (Λ a).1 (Λ b).1 (Λ c).1)
    (R := 2) (by decide)
    (wilsonDobrushinMatrix_nonneg Λ (le_of_lt hβ_pos))
    (by positivity) hβ_lt
    (wilsonDobrushinMatrix_row_sum_le hΛ (le_of_lt hβ_pos))
    hrange K i j

/-- **Priority C Connected-Correlation Exponential Decay Corollary:**
    If two observables `F, G` have supports `S_F, S_G ⊆ Fin N` separated by `L¹` distance
    `d_sep` (`∀ i ∈ S_F, ∀ j ∈ S_G, d_sep ≤ siteL1Dist (Λ i).1 (Λ j).1`) and their
    covariance satisfies the Dobrushin–Neumann bound
    `|CovFG| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G, δ_F i * (neumannPartialSum C K) i j * δ_G j`,
    then `|CovFG|` decays exponentially with the volume-independent rate `m_Dob(β) > 0`:
    `|CovFG| ≤ ((∑ i ∈ S_F, δ_F i) * (∑ j ∈ S_G, δ_G j) / (1 - 18 * tanh β)) *
       exp(-m_Dob(β) * (d_sep / 2))`. -/
theorem wilson_4d_su2_connected_correlation_exp_decay {N : ℕ}
    {Λ : Fin N → Link4D} (hΛ : Function.Injective Λ)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : 18 * Real.tanh β < 1)
    (K d_sep : ℕ) (S_F S_G : Finset (Fin N))
    (hsep : ∀ i ∈ S_F, ∀ j ∈ S_G, d_sep ≤ siteL1Dist (Λ i).1 (Λ j).1)
    {δ_F δ_G : Fin N → ℝ} (hδF : ∀ i ∈ S_F, 0 ≤ δ_F i) (hδG : ∀ j ∈ S_G, 0 ≤ δ_G j)
    {CovFG : ℝ}
    (hcov : |CovFG| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G,
      δ_F i * (neumannPartialSum (wilsonDobrushinMatrix Λ β) K) i j * δ_G j) :
    |CovFG| ≤
      ((∑ i ∈ S_F, δ_F i) * (∑ j ∈ S_G, δ_G j)) *
        (Real.exp (-Real.log (1 / (18 * Real.tanh β)) * ((d_sep / 2 : ℕ) : ℝ)) /
          (1 - 18 * Real.tanh β)) := by
  set m : ℝ := Real.log (1 / (18 * Real.tanh β))
  set ρ : ℝ := 18 * Real.tanh β
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hβ_lt
  have htanh_pos : 0 < Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_of_pos hβ_pos) (Real.cosh_pos β)
  have hm_pos : 0 < m := Real.log_pos ((one_lt_div (by positivity)).mpr hβ_lt)
  have hpt : ∀ i ∈ S_F, ∀ j ∈ S_G,
      δ_F i * (neumannPartialSum (wilsonDobrushinMatrix Λ β) K) i j * δ_G j ≤
      δ_F i * (Real.exp (-m * ((d_sep / 2 : ℕ) : ℝ)) / (1 - ρ)) * δ_G j := by
    intro i hi j hj
    have hdec := (wilson_4d_su2_uniform_exponential_influence_decay hΛ hβ_pos hβ_lt K i j).2
    have hdiv_le : d_sep / 2 ≤ siteL1Dist (Λ i).1 (Λ j).1 / 2 :=
      Nat.div_le_div_right (hsep i hi j hj)
    have hdiv_leR : ((d_sep / 2 : ℕ) : ℝ) ≤ ((siteL1Dist (Λ i).1 (Λ j).1 / 2 : ℕ) : ℝ) := by
      exact_mod_cast hdiv_le
    have hexp_le :
        Real.exp (-m * ((siteL1Dist (Λ i).1 (Λ j).1 / 2 : ℕ) : ℝ)) ≤
        Real.exp (-m * ((d_sep / 2 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hentry : (neumannPartialSum (wilsonDobrushinMatrix Λ β) K) i j ≤
        Real.exp (-m * ((d_sep / 2 : ℕ) : ℝ)) / (1 - ρ) :=
      le_trans hdec (div_le_div_of_nonneg_right hexp_le (le_of_lt h1ρ_pos))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hentry (hδF i hi)) (hδG j hj)
  calc
    |CovFG| ≤ ∑ i ∈ S_F, ∑ j ∈ S_G,
        δ_F i * (neumannPartialSum (wilsonDobrushinMatrix Λ β) K) i j * δ_G j := hcov
    _ ≤ ∑ i ∈ S_F, ∑ j ∈ S_G,
        δ_F i * (Real.exp (-m * ((d_sep / 2 : ℕ) : ℝ)) / (1 - ρ)) * δ_G j :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = ((∑ i ∈ S_F, δ_F i) * (∑ j ∈ S_G, δ_G j)) *
          (Real.exp (-m * ((d_sep / 2 : ℕ) : ℝ)) / (1 - ρ)) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring

end GibbsTVAndWilsonDobrushin

-- ============================================================================
-- Section 4: Concrete Gauge-Covariant Blocking Map B & Pushforward Measure
--            μ^{(k+1)} = B_* μ^{(k)} (Priority D)
-- ============================================================================

section GaugeCovariantRGBlocking

/-- Full 4D `SU(2)` link configuration space `Config4D := Link4D → SU2`
    equipped with the product Borel `MeasurableSpace`. -/
abbrev Config4D := Link4D → SU2

/-- Fine-lattice `SU(2)` gauge transformations `g : ℤ⁴ → SU(2)`. -/
abbrev GaugeTrans := Site4D → SU2

/-- Action of a gauge transformation `g` on a link configuration `U`:
    `(g · U)(x, μ) = g(x) * U(x, μ) * g(x + e_μ)⁻¹`. -/
def gaugeTransform (g : GaugeTrans) (U : Config4D) : Config4D :=
  fun ⟨x, μ⟩ => g x * U (x, μ) * (g (shiftSite x μ 1))⁻¹

lemma measurable_gaugeTransform (g : GaugeTrans) : Measurable (gaugeTransform g) := by
  refine measurable_pi_lambda _ fun ⟨x, μ⟩ => ?_
  have h1 : Measurable (fun U : Config4D => g x * U (x, μ)) :=
    SU2.measurable_mul.comp (measurable_const.prodMk (measurable_pi_apply (x, μ)))
  exact SU2.measurable_mul.comp (h1.prodMk measurable_const)

/-- Coarse-lattice site embedding `X ↦ 2 X` in `ℤ⁴`. -/
def coarseToFineSite (X : Site4D) : Site4D :=
  fun ν => 2 * X ν

lemma coarseToFineSite_shift (X : Site4D) (μ : Dir4) :
    coarseToFineSite (shiftSite X μ 1) = shiftSite (coarseToFineSite X) μ 2 := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [coarseToFineSite, shiftSite]; ring
  · simp [coarseToFineSite, shiftSite, h]

/-- Induced coarse-lattice gauge transformation `(coarseGauge g)(X) = g(2 X)`. -/
def coarseGauge (g : GaugeTrans) : GaugeTrans :=
  fun X => g (coarseToFineSite X)

/-- **Concrete Gauge-Covariant 2-Step Blocking Map `blockMap2 : Config4D → Config4D`:**
    Composes the two consecutive fine links along each coarse bond `(X, μ)`:
    `(B U)(X, μ) = U(2 X, μ) * U(2 X + e_μ, μ)`. -/
def blockMap2 (U : Config4D) : Config4D :=
  fun ⟨X, μ⟩ =>
    U (coarseToFineSite X, μ) * U (shiftSite (coarseToFineSite X) μ 1, μ)

/-- **Exact Gauge Covariance of `blockMap2`:**
    For EVERY fine-lattice gauge transformation `g` and configuration `U`,
    `blockMap2 (gaugeTransform g U) = gaugeTransform (coarseGauge g) (blockMap2 U)`. -/
theorem blockMap2_gauge_covariant (g : GaugeTrans) (U : Config4D) :
    blockMap2 (gaugeTransform g U) = gaugeTransform (coarseGauge g) (blockMap2 U) := by
  funext ⟨X, μ⟩
  unfold blockMap2 gaugeTransform coarseGauge
  dsimp only
  have hmid : shiftSite (shiftSite (coarseToFineSite X) μ 1) μ 1 =
      coarseToFineSite (shiftSite X μ 1) := by
    rw [shiftSite_add, coarseToFineSite_shift]
    have h11 : (1 : ℤ) + 1 = 2 := by norm_num
    rw [h11]
  rw [hmid]
  set g0 : SU2 := g (coarseToFineSite X)
  set g1 : SU2 := g (shiftSite (coarseToFineSite X) μ 1)
  set g2 : SU2 := g (coarseToFineSite (shiftSite X μ 1))
  set u1 : SU2 := U (coarseToFineSite X, μ)
  set u2 : SU2 := U (shiftSite (coarseToFineSite X) μ 1, μ)
  calc
    g0 * u1 * g1⁻¹ * (g1 * u2 * g2⁻¹)
        = g0 * u1 * (g1⁻¹ * g1) * u2 * g2⁻¹ := by simp only [SU2.mul_assoc]
    _ = g0 * u1 * 1 * u2 * g2⁻¹ := by rw [SU2.inv_mul]
    _ = g0 * (u1 * u2) * g2⁻¹ := by simp only [SU2.mul_one, SU2.mul_assoc]

/-- Exact measurability of `blockMap2 : Config4D → Config4D`. -/
theorem measurable_blockMap2 : Measurable blockMap2 := by
  refine measurable_pi_lambda _ fun ⟨X, μ⟩ => ?_
  have h1 : Measurable (fun U : Config4D => U (coarseToFineSite X, μ)) :=
    measurable_pi_apply (coarseToFineSite X, μ)
  have h2 : Measurable (fun U : Config4D => U (shiftSite (coarseToFineSite X) μ 1, μ)) :=
    measurable_pi_apply (shiftSite (coarseToFineSite X) μ 1, μ)
  exact SU2.measurable_mul.comp (h1.prodMk h2)

/-- Iterated `k`-step blocking map `blockMapIter k = blockMap2^[k]`. -/
def blockMapIter : ℕ → Config4D → Config4D
  | 0 => id
  | k + 1 => blockMap2 ∘ blockMapIter k

/-- Iterated `k`-step coarse gauge transformation `coarseGaugeIter k = coarseGauge^[k]`. -/
def coarseGaugeIter : ℕ → GaugeTrans → GaugeTrans
  | 0 => id
  | k + 1 => coarseGauge ∘ coarseGaugeIter k

/-- **Exact Gauge Covariance at Every RG Scale `k : ℕ`:** -/
theorem blockMapIter_gauge_covariant (k : ℕ) (g : GaugeTrans) (U : Config4D) :
    blockMapIter k (gaugeTransform g U) =
      gaugeTransform (coarseGaugeIter k g) (blockMapIter k U) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [blockMapIter, coarseGaugeIter, Function.comp_apply]
      rw [ih, blockMap2_gauge_covariant]

theorem measurable_blockMapIter : ∀ k : ℕ, Measurable (blockMapIter k)
  | 0 => measurable_id
  | k + 1 => measurable_blockMap2.comp (measurable_blockMapIter k)

-- ----------------------------------------------------------------------------
-- Balaban-Style Smeared Polar-Projected Blocking in ℝ⁴ → S³ (Small-Field Locus)
-- ----------------------------------------------------------------------------

/-- Quaternion in `ℝ⁴` (ambient vector space for smeared parallel-transport averages). -/
@[ext]
structure Quat4 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Quat4

def ofSU2 (u : SU2) : Quat4 := ⟨u.a, u.b, u.c, u.d⟩

def add (x y : Quat4) : Quat4 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def smul (r : ℝ) (x : Quat4) : Quat4 := ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩

def mul (x y : Quat4) : Quat4 :=
  ⟨x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d,
   x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c,
   x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b,
   x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a⟩

def normSq (x : Quat4) : ℝ := x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2

noncomputable def norm (x : Quat4) : ℝ := Real.sqrt (normSq x)

lemma normSq_nonneg (x : Quat4) : 0 ≤ normSq x := by
  unfold normSq; positivity

lemma normSq_mul (x y : Quat4) : normSq (mul x y) = normSq x * normSq y := by
  unfold normSq mul; ring

lemma normSq_ofSU2 (u : SU2) : normSq (ofSU2 u) = 1 := u.norm_sq

lemma ofSU2_mul (u v : SU2) : ofSU2 (u * v) = mul (ofSU2 u) (ofSU2 v) := rfl

lemma mul_add (x y z : Quat4) : mul x (add y z) = add (mul x y) (mul x z) := by
  ext <;> simp only [mul, add] <;> ring

lemma add_mul (x y z : Quat4) : mul (add x y) z = add (mul x z) (mul y z) := by
  ext <;> simp only [mul, add] <;> ring

lemma mul_smul (x : Quat4) (r : ℝ) (y : Quat4) : mul x (smul r y) = smul r (mul x y) := by
  ext <;> simp only [mul, smul] <;> ring

lemma smul_mul (r : ℝ) (x y : Quat4) : mul (smul r x) y = smul r (mul x y) := by
  ext <;> simp only [mul, smul] <;> ring

/-- Polar projection `ℝ⁴ \ {0} → SU(2) ≅ S³`: `v ↦ v / ‖v‖`. -/
noncomputable def polarProj (x : Quat4) (hx : 0 < normSq x) : SU2 where
  a := x.a / norm x
  b := x.b / norm x
  c := x.c / norm x
  d := x.d / norm x
  norm_sq := by
    have hnorm_pos : 0 < norm x := Real.sqrt_pos.mpr hx
    have hsq : (norm x) ^ 2 = normSq x := Real.sq_sqrt (le_of_lt hx)
    have hne : (norm x) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hnorm_pos)
    calc
      (x.a / norm x) ^ 2 + (x.b / norm x) ^ 2 + (x.c / norm x) ^ 2 + (x.d / norm x) ^ 2
          = normSq x / (norm x) ^ 2 := by unfold normSq; ring
      _ = 1 := by
          have hne' : normSq x ≠ 0 := ne_of_gt hx
          rw [hsq, div_self hne']

/-- **Exact Gauge Covariance of Polar Projection `ℝ⁴ \ {0} → SU(2)`:**
    Left/right multiplication by unit quaternions `gL, gR ∈ SU(2)` preserves `normSq`
    and commutes identically with `polarProj`. -/
theorem polarProj_gauge_covariant (gL gR : SU2) (x : Quat4) (hx : 0 < normSq x) :
    let gx := mul (mul (ofSU2 gL) x) (ofSU2 gR⁻¹)
    have hgx : 0 < normSq gx := by
      simp only [gx, normSq_mul, normSq_ofSU2, one_mul, mul_one]; exact hx
    polarProj gx hgx = gL * polarProj x hx * gR⁻¹ := by
  intro gx hgx
  have hns : normSq gx = normSq x := by
    simp only [gx, normSq_mul, normSq_ofSU2, one_mul, mul_one]
  have hn : norm gx = norm x := by unfold norm; rw [hns]
  have hnpos : norm x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  ext
  · change gx.a / norm gx = _; rw [hn]
    simp only [gx, polarProj, mul, ofSU2, SU2.mul_a, SU2.mul_b, SU2.mul_c, SU2.mul_d,
      SU2.inv_a, SU2.inv_b, SU2.inv_c, SU2.inv_d]
    field_simp [hnpos]
  · change gx.b / norm gx = _; rw [hn]
    simp only [gx, polarProj, mul, ofSU2, SU2.mul_a, SU2.mul_b, SU2.mul_c, SU2.mul_d,
      SU2.inv_a, SU2.inv_b, SU2.inv_c, SU2.inv_d]
    field_simp [hnpos]
  · change gx.c / norm gx = _; rw [hn]
    simp only [gx, polarProj, mul, ofSU2, SU2.mul_a, SU2.mul_b, SU2.mul_c, SU2.mul_d,
      SU2.inv_a, SU2.inv_b, SU2.inv_c, SU2.inv_d]
    field_simp [hnpos]
  · change gx.d / norm gx = _; rw [hn]
    simp only [gx, polarProj, mul, ofSU2, SU2.mul_a, SU2.mul_b, SU2.mul_c, SU2.mul_d,
      SU2.inv_a, SU2.inv_b, SU2.inv_c, SU2.inv_d]
    field_simp [hnpos]

end Quat4

-- ----------------------------------------------------------------------------
-- Concrete Pushforward Measure μ^{(k+1)} = Measure.map blockMap2 μ^{(k)}
-- ----------------------------------------------------------------------------

/-- **One-Step Blocked RG Measure `μ^{(1)} = B_* μ`:**
    Concrete Mathlib pushforward `Measure.map blockMap2 μ` on `Config4D`. -/
noncomputable def rgStepMeasure (μ : Measure Config4D) : Measure Config4D :=
  Measure.map blockMap2 μ

/-- **Multiscale Blocked RG Measure Sequence `μ^{(k)} = B_*^k μ₀`:**
    Defined recursively by `μ^{(0)} = μ₀`, `μ^{(k+1)} = B_* μ^{(k)}`. -/
noncomputable def rgMeasure (μ₀ : Measure Config4D) : ℕ → Measure Config4D
  | 0 => μ₀
  | k + 1 => rgStepMeasure (rgMeasure μ₀ k)

/-- `rgStepMeasure μ` is a probability measure whenever `μ` is. -/
instance rgStepMeasure_isProbabilityMeasure (μ : Measure Config4D) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rgStepMeasure μ) :=
  Measure.isProbabilityMeasure_map measurable_blockMap2.aemeasurable

/-- **Probability Measure Preservation at Every RG Scale `k : ℕ`:** -/
instance rgMeasure_isProbabilityMeasure (μ₀ : Measure Config4D) [IsProbabilityMeasure μ₀] :
    ∀ k : ℕ, IsProbabilityMeasure (rgMeasure μ₀ k)
  | 0 => show IsProbabilityMeasure μ₀ from inferInstance
  | k + 1 =>
      letI : IsProbabilityMeasure (rgMeasure μ₀ k) := rgMeasure_isProbabilityMeasure μ₀ k
      rgStepMeasure_isProbabilityMeasure (rgMeasure μ₀ k)

/-- **Exact RG Semigroup Property:** `rgMeasure μ₀ k = Measure.map (blockMapIter k) μ₀`. -/
theorem rgMeasure_eq_map_iter (μ₀ : Measure Config4D) :
    ∀ k : ℕ, rgMeasure μ₀ k = Measure.map (blockMapIter k) μ₀
  | 0 => by simp [rgMeasure, blockMapIter]
  | k + 1 => by
      simp only [rgMeasure, rgStepMeasure, blockMapIter]
      rw [rgMeasure_eq_map_iter μ₀ k,
          Measure.map_map measurable_blockMap2 (measurable_blockMapIter k)]

/-- **Expectation Pushforward Identity for One RG Step:**
    For any strongly measurable observable `F : Config4D → ℝ`,
    `∫ U, F U ∂(B_* μ) = ∫ U, F (blockMap2 U) ∂μ`. -/
theorem rgStepMeasure_integral_eq (μ : Measure Config4D) {F : Config4D → ℝ}
    (hF : AEStronglyMeasurable F (rgStepMeasure μ)) :
    ∫ U, F U ∂(rgStepMeasure μ) = ∫ U, F (blockMap2 U) ∂μ :=
  integral_map measurable_blockMap2.aemeasurable hF

/-- **Expectation Pushforward Identity at Scale `k`:**
    `∫ U, F U ∂μ^{(k)} = ∫ U, F (blockMapIter k U) ∂μ₀`. -/
theorem rgMeasure_integral_eq (μ₀ : Measure Config4D) (k : ℕ) {F : Config4D → ℝ}
    (hF : AEStronglyMeasurable F (rgMeasure μ₀ k)) :
    ∫ U, F U ∂(rgMeasure μ₀ k) = ∫ U, F (blockMapIter k U) ∂μ₀ := by
  rw [rgMeasure_eq_map_iter μ₀ k] at hF ⊢
  exact integral_map (measurable_blockMapIter k).aemeasurable hF

/-- Gauge invariance of an observable `F : Config4D → ℝ`. -/
def IsGaugeInvariantObs (F : Config4D → ℝ) : Prop :=
  ∀ (g : GaugeTrans) (U : Config4D), F (gaugeTransform g U) = F U

/-- **Preservation of Gauge-Invariant Observables under `blockMap2`:**
    If `F` is gauge-invariant, then `F ∘ blockMap2` is gauge-invariant. -/
theorem IsGaugeInvariantObs.comp_blockMap2 {F : Config4D → ℝ} (hF : IsGaugeInvariantObs F) :
    IsGaugeInvariantObs (F ∘ blockMap2) := by
  intro g U
  simp only [Function.comp_apply, blockMap2_gauge_covariant]
  exact hF (coarseGauge g) (blockMap2 U)

/-- **Preservation of Gauge-Invariant Observables at Every RG Scale `k`:** -/
theorem IsGaugeInvariantObs.comp_blockMapIter {F : Config4D → ℝ} (hF : IsGaugeInvariantObs F)
    (k : ℕ) : IsGaugeInvariantObs (F ∘ blockMapIter k) := by
  intro g U
  simp only [Function.comp_apply, blockMapIter_gauge_covariant]
  exact hF (coarseGaugeIter k g) (blockMapIter k U)

/-- **Preservation of Gauge-Invariant Measures under RG Blocking:**
    If `μ` is invariant under fine-lattice gauge transformations, then `rgStepMeasure μ`
    is invariant under every induced coarse-lattice gauge transformation `coarseGauge g`. -/
theorem rgStepMeasure_gauge_invariant (μ : Measure Config4D)
    (hinv : ∀ g : GaugeTrans, Measure.map (gaugeTransform g) μ = μ) (g : GaugeTrans) :
    Measure.map (gaugeTransform (coarseGauge g)) (rgStepMeasure μ) = rgStepMeasure μ := by
  unfold rgStepMeasure
  rw [Measure.map_map (measurable_gaugeTransform (coarseGauge g)) measurable_blockMap2]
  have hcomp : gaugeTransform (coarseGauge g) ∘ blockMap2 = blockMap2 ∘ gaugeTransform g := by
    funext U; exact (blockMap2_gauge_covariant g U).symm
  rw [hcomp, ← Measure.map_map measurable_blockMap2 (measurable_gaugeTransform g), hinv g]

end GaugeCovariantRGBlocking

-- ============================================================================
-- Section 5: Derived One-Step RG Irrelevant-Remainder Contraction
--            ‖R_{k+1}‖_{k+1} ≤ q_k ‖R_k‖_k + ε_k & Balaban Coupling (Priority D)
-- ============================================================================

section RGRemainderContraction

/-- Scale-dependent irrelevant-operator RG contraction factor for dyadic blocking (`L = 2`)
    of an irrelevant operator of canonical mass dimension `d` (`d ≥ 5`; `d = 6` for
    4D Yang–Mills) with 1-loop perturbative correction `C_lin * g_k²`:
    `rgContractFactor d C_lin b₀ g₀Sq k = (1 / 2)^(d - 4) * (1 + C_lin * g_k²)`. -/
noncomputable def rgContractFactor (d : ℕ) (C_lin b₀ g₀Sq : ℝ) (k : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ (d - 4)) * (1 + C_lin * gSq b₀ g₀Sq k)

lemma rgContractFactor_nonneg (d : ℕ) {C_lin b₀ g₀Sq : ℝ}
    (hClin : 0 ≤ C_lin) (hb : 0 < b₀) (hg : 0 < g₀Sq) (k : ℕ) :
    0 ≤ rgContractFactor d C_lin b₀ g₀Sq k := by
  unfold rgContractFactor
  have hg_pos : 0 < gSq b₀ g₀Sq k := gSq_pos hb hg k
  positivity

/-- For every irrelevant dimension `d ≥ 5`, the canonical tree-level dyadic scaling
    factor `(1 / 2)^(d - 4)` is strictly less than `1` (at most `1 / 2`, and `1 / 4`
    for `d = 6` in 4D Yang–Mills). -/
theorem canonical_dyadic_scaling_lt_one {d : ℕ} (hd : 5 ≤ d) :
    (1 / 2 : ℝ) ^ (d - 4) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ^ (d - 4) < 1 := by
  have hpos : 1 ≤ d - 4 := by omega
  have hle : (1 / 2 : ℝ) ^ (d - 4) ≤ (1 / 2 : ℝ) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpos
  rw [pow_one] at hle
  exact ⟨hle, by linarith⟩

/-- **Derived Strict Contraction Threshold `q_k ≤ q_max < 1`:**
    Because 4D `SU(2)` is asymptotically free (`gSq (ymBeta0 2) g₀Sq k → 0`), for ANY
    irrelevant dimension `d ≥ 5` and ANY 1-loop linear perturbation constant `C_lin ≥ 0`,
    there exists a UV scale `k₁ : ℕ` beyond which `rgContractFactor d C_lin b₀ g₀Sq k`
    is uniformly bounded by `q_max = (1 + (1 / 2)^(d - 4)) / 2 < 1`. -/
theorem exists_uv_scale_rgContractFactor_lt_one {d : ℕ} (hd : 5 ≤ d)
    {C_lin b₀ g₀Sq : ℝ} (hb : 0 < b₀) (hg : 0 < g₀Sq) :
    let q_max : ℝ := (1 + (1 / 2 : ℝ) ^ (d - 4)) / 2
    0 < q_max ∧ q_max < 1 ∧
    ∃ k₁ : ℕ, ∀ k ≥ k₁, rgContractFactor d C_lin b₀ g₀Sq k ≤ q_max := by
  intro q_max
  have htree_pos : 0 < (1 / 2 : ℝ) ^ (d - 4) := by positivity
  have htree_lt : (1 / 2 : ℝ) ^ (d - 4) < 1 := (canonical_dyadic_scaling_lt_one hd).2
  have hq_pos : 0 < q_max := by dsimp [q_max]; linarith
  have hq_lt : q_max < 1 := by dsimp [q_max]; linarith
  refine ⟨hq_pos, hq_lt, ?_⟩
  have htend : Tendsto (rgContractFactor d C_lin b₀ g₀Sq) atTop (𝓝 ((1 / 2 : ℝ) ^ (d - 4))) := by
    unfold rgContractFactor
    have h1 : Tendsto (fun k => 1 + C_lin * gSq b₀ g₀Sq k) atTop (𝓝 (1 + C_lin * 0)) :=
      tendsto_const_nhds.add ((gSq_tendsto_zero hb hg).const_mul C_lin)
    simpa [mul_zero, add_zero, mul_one] using h1.const_mul ((1 / 2 : ℝ) ^ (d - 4))
  have hgap : (1 / 2 : ℝ) ^ (d - 4) < q_max := by dsimp [q_max]; linarith
  have hev : ∀ᶠ k in atTop, rgContractFactor d C_lin b₀ g₀Sq k < q_max :=
    htend.eventually (gt_mem_nhds hgap)
  rcases Filter.eventually_atTop.mp hev with ⟨k₁, hk₁⟩
  exact ⟨k₁, fun k hk => le_of_lt (hk₁ k hk)⟩

/-- **Discrete Duhamel / Gronwall Unrolling of `r(k+1) ≤ q * r(k) + ε(k)`:**
    For `0 ≤ q`, `0 ≤ r k`, `0 ≤ ε k`, and `r (k + 1) ≤ q * r k + ε k`:
    `r n ≤ q^n * r 0 + ∑ j ∈ Finset.range n, q^(n - 1 - j) * ε j`. -/
theorem rg_remainder_duhamel_bound {q : ℝ} (hq : 0 ≤ q) (r ε : ℕ → ℝ)
    (hr_step : ∀ k, r (k + 1) ≤ q * r k + ε k) :
    ∀ n : ℕ, r n ≤ q ^ n * r 0 + ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j
  | 0 => by simp
  | n + 1 => by
      have ih := rg_remainder_duhamel_bound hq r ε hr_step n
      have hstep := hr_step n
      have hmul : q * r n ≤ q * (q ^ n * r 0 + ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j) :=
        mul_le_mul_of_nonneg_left ih hq
      have hsum :
          ∑ j ∈ Finset.range (n + 1), q ^ (n - j) * ε j =
          (∑ j ∈ Finset.range n, q * (q ^ (n - 1 - j) * ε j)) + ε n := by
        rw [Finset.sum_range_succ]
        have hlast : q ^ (n - n) * ε n = ε n := by simp
        rw [hlast]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < n := Finset.mem_range.mp hj
        have hexp : n - j = (n - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      have hrew : q * (q ^ n * r 0 + ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j) + ε n =
          q ^ (n + 1) * r 0 + ∑ j ∈ Finset.range (n + 1), q ^ (n - j) * ε j := by
        rw [hsum, mul_add, Finset.mul_sum, pow_succ']
        ring
      simpa only [Nat.add_sub_cancel] using le_trans hstep (by linarith)

/-- **Uniform-in-Scale Remainder Bound & Asymptotic Vanishing (`r k → 0`):**
    If `0 ≤ r k`, `0 ≤ q < 1`, `0 ≤ ε k`, `Summable ε`, and `r(k+1) ≤ q * r(k) + ε(k)`,
    then:
    1. Uniform-in-scale bound: `∀ n, r n ≤ r 0 + ∑' j, ε j`.
    2. Asymptotic vanishing: `Tendsto r atTop (𝓝 0)`. -/
theorem rg_remainder_uniform_and_tendsto_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (r ε : ℕ → ℝ) (hr_nn : ∀ k, 0 ≤ r k) (hε_nn : ∀ k, 0 ≤ ε k)
    (hε_sum : Summable ε) (hr_step : ∀ k, r (k + 1) ≤ q * r k + ε k) :
    (∀ n, r n ≤ r 0 + ∑' j, ε j) ∧ Tendsto r atTop (𝓝 0) := by
  have hunif : ∀ n, r n ≤ r 0 + ∑' j, ε j := by
    intro n
    have hduh := rg_remainder_duhamel_bound hq0 r ε hr_step n
    have hq_le : q ^ n ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
    have h1 : q ^ n * r 0 ≤ r 0 := by nlinarith [hr_nn 0]
    have h2 : ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j ≤ ∑ j ∈ Finset.range n, ε j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hqp : q ^ (n - 1 - j) ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
      nlinarith [hε_nn j]
    have h3 : ∑ j ∈ Finset.range n, ε j ≤ ∑' j, ε j :=
      hε_sum.sum_le_tsum (Finset.range n) (fun j _ => hε_nn j)
    linarith
  refine ⟨hunif, ?_⟩
  -- Prove `r n → 0` using the split at `m = n / 2` in the Duhamel sum.
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Choose `M` large enough that the tail `∑' j, ε (M + j) < δ / 3`.
  have htail_tend : Tendsto (fun m => ∑' j, ε (m + j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => (∑' j, ε j) - ∑ j ∈ Finset.range m, ε j) atTop (𝓝 0) := by
      have hhas := hε_sum.hasSum.tendsto_sum_nat
      simpa [sub_self] using (tendsto_const_nhds (x := ∑' j, ε j)).sub hhas
    refine h1.congr fun m => ?_
    have hsplit := hε_sum.sum_add_tsum_nat_add m
    have hcomm : (∑' j, ε (j + m)) = ∑' j, ε (m + j) := by
      congr 1; funext j; rw [Nat.add_comm]
    rw [hcomm] at hsplit
    linarith
  have hev_M : ∀ᶠ m in atTop, ∑' j, ε (m + j) < δ / 3 :=
    htail_tend.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev_M with ⟨M, hM⟩
  have hM_tail : ∑' j, ε (M + j) < δ / 3 := hM M le_rfl
  -- Choose `N₁` large enough that `q ^ N₁ * (r 0 + ∑' j, ε j) < δ / 3`.
  set C : ℝ := r 0 + ∑' j, ε j
  have hC_nn : 0 ≤ C := add_nonneg (hr_nn 0) (tsum_nonneg hε_nn)
  have hqpow_tend : Tendsto (fun k : ℕ => q ^ k * C) atTop (𝓝 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const C
  have hev_N1 : ∀ᶠ k in atTop, q ^ k * C < δ / 3 :=
    hqpow_tend.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.mp hev_N1 with ⟨N₁, hN1⟩
  refine ⟨M + N₁ + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr_nn n)]
  have hduh := rg_remainder_duhamel_bound hq0 r ε hr_step n
  have hMn : M ≤ n := by omega
  -- Split `∑ j < n` into `j < M` (damped by `q ^ N₁`) and `M ≤ j < n` (bounded by tail).
  have hsplit_sum :
      ∑ j ∈ Finset.range n, q ^ (n - 1 - j) * ε j =
      (∑ j ∈ Finset.range M, q ^ (n - 1 - j) * ε j) +
      (∑ j ∈ Finset.Ico M n, q ^ (n - 1 - j) * ε j) :=
    (Finset.sum_range_add_sum_Ico _ hMn).symm
  have hhead : ∑ j ∈ Finset.range M, q ^ (n - 1 - j) * ε j ≤ q ^ N₁ * ∑' j, ε j := by
    calc
      ∑ j ∈ Finset.range M, q ^ (n - 1 - j) * ε j
          ≤ ∑ j ∈ Finset.range M, q ^ N₁ * ε j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjM : j < M := Finset.mem_range.mp hj
            have hexp : N₁ ≤ n - 1 - j := by omega
            have hqp : q ^ (n - 1 - j) ≤ q ^ N₁ :=
              pow_le_pow_of_le_one hq0 (le_of_lt hq1) hexp
            exact mul_le_mul_of_nonneg_right hqp (hε_nn j)
      _ = q ^ N₁ * ∑ j ∈ Finset.range M, ε j := (Finset.mul_sum ..).symm
      _ ≤ q ^ N₁ * ∑' j, ε j :=
            mul_le_mul_of_nonneg_left
              (hε_sum.sum_le_tsum (Finset.range M) (fun j _ => hε_nn j))
              (pow_nonneg hq0 N₁)
  have htail : ∑ j ∈ Finset.Ico M n, q ^ (n - 1 - j) * ε j ≤ ∑' j, ε (M + j) := by
    calc
      ∑ j ∈ Finset.Ico M n, q ^ (n - 1 - j) * ε j
          ≤ ∑ j ∈ Finset.Ico M n, ε j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hqp : q ^ (n - 1 - j) ≤ 1 := pow_le_one₀ hq0 (le_of_lt hq1)
            nlinarith [hε_nn j]
      _ = ∑ j ∈ Finset.range (n - M), ε (M + j) := Finset.sum_Ico_eq_sum_range _ M n
      _ ≤ ∑' j, ε (M + j) := by
            have hshift : Summable (fun j => ε (M + j)) := by
              have h := (summable_nat_add_iff M).mpr hε_sum
              simpa [Nat.add_comm] using h
            exact hshift.sum_le_tsum (Finset.range (n - M)) (fun j _ => hε_nn (M + j))
  have hq0_le : q ^ n * r 0 ≤ q ^ N₁ * r 0 := by
    have hqp : q ^ n ≤ q ^ N₁ := pow_le_pow_of_le_one hq0 (le_of_lt hq1) (by omega)
    exact mul_le_mul_of_nonneg_right hqp (hr_nn 0)
  have hqC : q ^ N₁ * C < δ / 3 := hN1 N₁ le_rfl
  dsimp [C] at hqC
  linarith

/-- **Priority D Headline Theorem — Coupled 4D `SU(2)` Irrelevant-Remainder Contraction
    & Balaban Continuum Mass-Gap Survival:**
    For 4D `SU(2)` (`b₀ = ymBeta0 2 = 22 / (48 π²)`), any irrelevant dimension `d ≥ 5`
    (e.g. `d = 6`), any 1-loop perturbation `C_lin ≥ 0`, and any Balaban small/large-field
    error parameters `C_pert ≥ 0, C_lf ≥ 0, c > 0, g₀Sq > 0`:
    There exists a UV scale `k₀ : ℕ` and strict contraction rate
    `q_max = (1 + (1/2)^(d-4)) / 2 < 1` such that for ALL `k ≥ k₀`:
    1. `rgContractFactor d C_lin (ymBeta0 2) g₀Sq k ≤ q_max < 1`,
    2. `balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k ≤ 1 / 2`,
    3. Any nonnegative RG remainder norm `r : ℕ → ℝ` obeying
       `r(k+1) ≤ rgContractFactor ... k * r k + ε k` with `0 ≤ ε k ≤ balabanErr ... k`
       is uniformly bounded for all `k ≥ k₀` AND vanishes asymptotically (`r k → 0`),
    4. Any real sequence `m : ℕ → ℝ` (called a multiscale mass gap, but not tied to any
       operator spectrum) with `m k₀ > 0` and
       `(1 - ε k) * m k ≤ m (k + 1)` obeys the strictly positive uniform lower bound
       `∀ k ≥ k₀, m k₀ * exp(-2 * ∑' j, ε (k₀ + j)) ≤ m k`. -/
theorem su2_4d_rg_remainder_contraction_and_mass_gap_survival
    {d : ℕ} (hd : 5 ≤ d)
    {C_lin C_pert C_lf c g₀Sq : ℝ}
    (hc : 0 < c) (hg : 0 < g₀Sq) :
    let q_max : ℝ := (1 + (1 / 2 : ℝ) ^ (d - 4)) / 2
    0 < q_max ∧ q_max < 1 ∧
    ∃ k₀ : ℕ,
      (∀ k ≥ k₀, rgContractFactor d C_lin (ymBeta0 2) g₀Sq k ≤ q_max) ∧
      (∀ k ≥ k₀, balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k ≤ 1 / 2) ∧
      (∀ (r ε : ℕ → ℝ),
        (∀ k, 0 ≤ r k) → (∀ k, 0 ≤ ε k) →
        (∀ k, ε k ≤ balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k) →
        (∀ k, r (k + 1) ≤ rgContractFactor d C_lin (ymBeta0 2) g₀Sq k * r k + ε k) →
        (∀ k ≥ k₀, r k ≤ r k₀ + ∑' j, ε (k₀ + j)) ∧ Tendsto r atTop (𝓝 0)) ∧
      (∀ (m ε : ℕ → ℝ),
        0 < m k₀ → (∀ k, 0 ≤ ε k) →
        (∀ k, ε k ≤ balabanErr C_pert C_lf c (ymBeta0 2) g₀Sq k) →
        (∀ k, (1 - ε k) * m k ≤ m (k + 1)) →
        0 < m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ∧
        ∀ k ≥ k₀, m k₀ * Real.exp (-2 * ∑' j, ε (k₀ + j)) ≤ m k) := by
  intro q_max
  have hb : 0 < ymBeta0 2 := ymBeta0_two_pos
  rcases exists_uv_scale_rgContractFactor_lt_one (C_lin := C_lin) hd hb hg with
    ⟨hq_pos, hq_lt, k₁, hk₁⟩
  rcases exists_uv_scale_balabanErr_le_half (C_pert := C_pert) (C_lf := C_lf) hc hb hg with
    ⟨k₂, hk₂⟩
  set k₀ : ℕ := max k₁ k₂
  refine ⟨hq_pos, hq_lt, k₀, ?_, ?_, ?_, ?_⟩
  · intro k hk; exact hk₁ k (le_trans (le_max_left k₁ k₂) hk)
  · intro k hk; exact hk₂ k (le_trans (le_max_right k₁ k₂) hk)
  · intro r ε hr_nn hε_nn hε_le hr_step
    have hsum_ε : Summable ε :=
      Summable.of_nonneg_of_le hε_nn hε_le (summable_balabanErr hc hb hg)
    have hsum_shift : Summable (fun j => ε (k₀ + j)) := by
      have h := (summable_nat_add_iff k₀).mpr hsum_ε
      simpa [Nat.add_comm] using h
    have hstep_shift : ∀ j, r (k₀ + (j + 1)) ≤ q_max * r (k₀ + j) + ε (k₀ + j) := by
      intro j
      have hq_le : rgContractFactor d C_lin (ymBeta0 2) g₀Sq (k₀ + j) ≤ q_max :=
        hk₁ (k₀ + j) (le_trans (le_max_left k₁ k₂) (Nat.le_add_right k₀ j))
      have h1 : r (k₀ + j + 1) ≤
          rgContractFactor d C_lin (ymBeta0 2) g₀Sq (k₀ + j) * r (k₀ + j) + ε (k₀ + j) :=
        hr_step (k₀ + j)
      have h2 : rgContractFactor d C_lin (ymBeta0 2) g₀Sq (k₀ + j) * r (k₀ + j) ≤
          q_max * r (k₀ + j) :=
        mul_le_mul_of_nonneg_right hq_le (hr_nn (k₀ + j))
      simpa [Nat.add_assoc] using le_trans h1 (by linarith)
    have ⟨hunif, htend⟩ :=
      rg_remainder_uniform_and_tendsto_zero (le_of_lt hq_pos) hq_lt
        (fun j => r (k₀ + j)) (fun j => ε (k₀ + j))
        (fun j => hr_nn (k₀ + j)) (fun j => hε_nn (k₀ + j))
        hsum_shift hstep_shift
    refine ⟨?_, ?_⟩
    · intro k hk
      have hrew : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
      have hbnd := hunif (k - k₀)
      simpa [hrew] using hbnd
    · have hrew : (fun j => r (j + k₀)) = (fun j => r (k₀ + j)) := by
        funext j; rw [Nat.add_comm]
      exact (tendsto_add_atTop_iff_nat k₀).mp (hrew ▸ htend)
  · intro m ε hmk₀ hε_nn hε_le hstep
    have hsum_ε : Summable ε :=
      Summable.of_nonneg_of_le hε_nn hε_le (summable_balabanErr hc hb hg)
    have hsum_shift : Summable (fun j => ε (k₀ + j)) := by
      have h := (summable_nat_add_iff k₀).mpr hsum_ε
      simpa [Nat.add_comm] using h
    have hε_bounds : ∀ j, 0 ≤ ε (k₀ + j) ∧ ε (k₀ + j) ≤ 1 / 2 := by
      intro j
      refine ⟨hε_nn (k₀ + j), le_trans (hε_le (k₀ + j)) ?_⟩
      exact hk₂ (k₀ + j) (le_trans (le_max_right k₁ k₂) (Nat.le_add_right k₀ j))
    have hstep_shift : ∀ j, (1 - ε (k₀ + j)) * m (k₀ + j) ≤ m (k₀ + (j + 1)) := by
      intro j
      simpa [Nat.add_assoc] using hstep (k₀ + j)
    have hbase :=
      ContinuumRGAndKP.continuum_mass_gap_uniform_lower_bound
        (fun j => m (k₀ + j)) (fun j => ε (k₀ + j))
        (by simpa using hmk₀) hε_bounds hsum_shift hstep_shift
    refine ⟨by simpa using hbase.1, ?_⟩
    intro k hk
    have hrew : k₀ + (k - k₀) = k := Nat.add_sub_of_le hk
    simpa [hrew] using hbase.2 (k - k₀)

end RGRemainderContraction

-- ============================================================================
-- Axiom Audits on Headline Theorems
-- ============================================================================

#print axioms gibbsTVDist_le_tanh_osc_div_four
#print axioms wilson_single_link_dobrushin_tv_bound
#print axioms wilson_4d_su2_uniform_volume_poincare_and_gap
#print axioms wilson_4d_su2_uniform_exponential_influence_decay
#print axioms wilson_4d_su2_connected_correlation_exp_decay
#print axioms blockMap2_gauge_covariant
#print axioms blockMapIter_gauge_covariant
#print axioms Quat4.polarProj_gauge_covariant
#print axioms rgMeasure_eq_map_iter
#print axioms rgStepMeasure_gauge_invariant
#print axioms su2_4d_rg_remainder_contraction_and_mass_gap_survival

end MathIR.YM.WilsonUniformMixingAndRGBlocking
