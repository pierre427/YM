/-
  MathIR/YM/BridgeOneSoftModes.lean
  ---------------------------------
  BRIDGE-1, resampling sprint lane RS-4 (fixed-physical-box soft modes), 2026-12-01.
  `leanprover/lean4:v4.32.0`, Mathlib.

  Part A (actual objects of `CanonicalTransferOperatorVacuum`, periodic spatial torus
  `spatialTorus3D L`):
  * `flipOn F U` multiplies the links in `F` by the central element `-1`.  For a link set that
    meets every plaquette in an even pattern (`PlaqEven`), the plaquette holonomies, the spatial
    Wilson action, the inter-slice kinetic term (both slices flipped) and the Wilson transfer
    kernel are unchanged (`plaqHolonomy_flipOn`, `spatialWilsonAction_flipOn`,
    `interSliceKinetic_flipOn`, `wilsonTransferKernel_flipOn`), and `flipOn F` preserves the
    product Haar measure `sliceHaar` (`measurePreserving_flipOn`).
  * `centreSet i c` = the direction-`i` links crossing the plane `x_i = c`; it is `PlaqEven` for
    every `L` (`centreSet_plaqEven`).  These are the centre (`ℤ₂³`, electric-flux / toron)
    symmetries of the periodic slice; `CentreEven f` is the centre-even sector.
  * `flipOn_mixOn`: centre flips commute with colour-class replacement, so the plaquette-proper
    colour update of `BridgeOneColorFactorization` maps centre-even observables to centre-even
    observables (the measure-theoretic statement is the written corollary in the report).
  * Winding lines `windingHol d u v U` (ordered product over a straight periodic line).  The
    flip across a plane transverse to the line multiplies the holonomy by `-1`
    (`windingHol_centreFlip_same`); other flips leave it unchanged.  Hence `½Tr W` is centre-odd
    (`halfReTr_windingHol_centreFlip_same`) and products of two parallel winding traces are
    centre-even (`toronPair_centreEven`).
  * `toronMap`: the vector of all parallel-pair products, a centre-even (`toronMap_centreEven`),
    continuous function of the slice; it is a zero-mode (toron) coordinate in the flat sector
    only.  `toronSigma` is its σ-algebra.  `toron_total_variance` is the generic law of total
    variance (Mathlib `integral_condVar_add_variance_condExp`) for `toronSigma`, valid for any
    probability law on the slice and hence applicable to `π`:
    `Var f = E Var(f | toronSigma) + Var E(f | toronSigma)`.
  Part B (abstract, labelled as such):
  * `soft_hard_split`: if `Var = V_hard + V_soft`, `γ₁ V_hard ≤ D` (non-zero modes),
    `γ₀ V_soft ≤ D₀` (zero-mode quotient) and the explicit coupling `D₀ ≤ 2D + 2K V_hard`, then
    `γ₀ γ₁ Var ≤ (γ₀ + 2γ₁ + 2K) D`.
  * `fixedBox_kappa_little_o`: the order-of-limits statement behind the RS-4 obstruction.  If
    `κ(a) ⌈ℓ/a⌉ β(a) v₀ ≤ K` (the heat-bath move bound times a non-degenerate zero-mode spread
    `v₀`; both are HYPOTHESES here, see the report) and `β(a) → ∞` as `a → 0⁺`, then for every
    `c > 0`, eventually `κ(a) < c·a`.
  Part C (Gaussian calibration controls only):
  * `chain_condVar_ratio`: periodic scalar chain (one Maxwell mode of energy `E`, `n` slices):
    `(1/(2 cosh E)) / G(0) = tanh E · tanh(nE/2) ≤ E`.  Reading `1/(2 cosh E)` as the variance
    of a slice given both time neighbours is an unproved remark (meaningful only for `n ≥ 3`).
  * `column_slice_vs_poincare`: Dirichlet column of even length `L`: the slice-restricted ratio
    is exactly `2/L`; the ratio obtained through the `L²/4` box Poincaré constant is `2/L²`,
    one factor of `L` smaller.

  classification: derived_lemma (Part A: Category A infrastructure on actual Wilson objects;
  Part B: abstract arithmetic; Part C: Gaussian reference arithmetic).  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - No lower or upper bound on the colour coercivity `κ_R(β, L)` of the actual Wilson law, at any
    coupling.  The hypotheses of `soft_hard_split` and of `fixedBox_kappa_little_o` are NOT
    verified on the Wilson measure here; the report labels them [written proof] / [conjecture].
  - `toronMap` is a centre-even zero-mode coordinate only in the flat (zero-curvature) sector; on
    general configurations its traces carry ultraviolet content, and no smeared/renormalized
    toron coordinate is constructed.
  - The measure-theoretic statement that the colour operator `R` commutes with centre flips is
    not formalized (only the pointwise commutation and the Haar invariance are).  It also needs
    flip-invariance of the vacuum, `ψ₀ ∘ flipOn F = ψ₀` (from simplicity of the principal
    eigenvalue plus kernel and Haar invariance), which is not formalized here.
  - Part C is the Gaussian (Maxwell / axial column) reference model, not the Wilson measure.
  - No continuum limit, no physical-units statement, no mass gap.
-/
import Mathlib.Probability.CondVar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathIR.YM.BridgeOneColorFactorization
import MathIR.YM.BridgeOneMaxwellChain
import MathIR.YM.SU2GeneralLBlockAxialCoercivityBridge

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.BridgeOneSoftModes

open MeasureTheory ProbabilityTheory Filter Topology
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.BridgeOneColorFactorization

noncomputable section

/-! ## Part A.1: the central element -/

local notation "zc" => su2NegOne

lemma negOne_mul_negOne : zc * zc = 1 := by
  apply SU2Mat.ext
  change -(1 : Matrix (Fin 2) (Fin 2) ℂ) * -(1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  simp

lemma inv_negOne_mul (x : SU2Mat) : (zc * x)⁻¹ = zc * x⁻¹ := by
  rw [mul_inv_rev, su2NegOne_inv, ← su2NegOne_mul_comm]

lemma mul_negOne_mul (x y : SU2Mat) : x * (zc * y) = zc * (x * y) := by
  rw [← mul_assoc, ← su2NegOne_mul_comm, mul_assoc]

lemma negOne_negOne_mul (w : SU2Mat) : zc * (zc * w) = w := by
  rw [← mul_assoc, negOne_mul_negOne, one_mul]

/-! ## Part A.2: sign flips on a link set -/

section Flip

variable {S : SpatialSlice}

/-- Multiply the links in `F` by the central element `-1`. -/
def flipOn (F : S.Edge → Prop) [DecidablePred F] (U : SpatialConfig S) : SpatialConfig S :=
  fun e => if F e then zc * U e else U e

/-- `F` meets every plaquette evenly: opposite edges are flipped together. -/
def PlaqEven (S : SpatialSlice) (F : S.Edge → Prop) : Prop :=
  ∀ p : S.Plaq, (F (S.p0 p) ↔ F (S.p2 p)) ∧ (F (S.p1 p) ↔ F (S.p3 p))

variable (F : S.Edge → Prop) [DecidablePred F]

lemma flipOn_flipOn (U : SpatialConfig S) : flipOn F (flipOn F U) = U := by
  funext e; unfold flipOn; split_ifs <;> simp [negOne_negOne_mul]

theorem plaqHolonomy_flipOn (hF : PlaqEven S F) (U : SpatialConfig S) (p : S.Plaq) :
    plaqHolonomy S (flipOn F U) p = plaqHolonomy S U p := by
  obtain ⟨h02, h13⟩ := hF p
  unfold plaqHolonomy flipOn
  by_cases h0 : F (S.p0 p) <;> by_cases h1 : F (S.p1 p)
  · have h2 : F (S.p2 p) := h02.mp h0
    have h3 : F (S.p3 p) := h13.mp h1
    simp only [h0, h1, h2, h3, if_true, mul_assoc, inv_negOne_mul, mul_negOne_mul,
      negOne_negOne_mul]
  · have h2 : F (S.p2 p) := h02.mp h0
    have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp only [h0, h1, h2, h3, if_true, if_false, mul_assoc, inv_negOne_mul, mul_negOne_mul,
      negOne_negOne_mul]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    have h3 : F (S.p3 p) := h13.mp h1
    simp only [h0, h1, h2, h3, if_true, if_false, mul_assoc, inv_negOne_mul, mul_negOne_mul,
      negOne_negOne_mul]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp only [h0, h1, h2, h3, if_false]

theorem spatialWilsonAction_flipOn (hF : PlaqEven S F) (U : SpatialConfig S) :
    spatialWilsonAction S (flipOn F U) = spatialWilsonAction S U := by
  unfold spatialWilsonAction
  exact Finset.sum_congr rfl fun p _ => by rw [plaqHolonomy_flipOn F hF]

/-- The inter-slice kinetic term is invariant when the same flip acts on both slices
(no evenness hypothesis needed). -/
theorem interSliceKinetic_flipOn (U U' : SpatialConfig S) :
    interSliceKinetic S (flipOn F U) (flipOn F U') = interSliceKinetic S U U' := by
  unfold interSliceKinetic
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold flipOn
  split_ifs
  · rw [inv_negOne_mul, mul_assoc, mul_negOne_mul, negOne_negOne_mul]
  · rfl

theorem wilsonTransferKernel_flipOn (hF : PlaqEven S F) (β : ℝ) (U U' : SpatialConfig S) :
    wilsonTransferKernel S β (flipOn F U) (flipOn F U') = wilsonTransferKernel S β U U' := by
  unfold wilsonTransferKernel
  rw [spatialWilsonAction_flipOn F hF, spatialWilsonAction_flipOn F hF,
    interSliceKinetic_flipOn F]

/-- A sign flip preserves the product Haar measure on slice configurations. -/
theorem measurePreserving_flipOn :
    MeasurePreserving (flipOn F) (sliceHaar S) (sliceHaar S) := by
  have h := measurePreserving_pi (fun _ : S.Edge => su2Haar) (fun _ : S.Edge => su2Haar)
    (f := fun e (x : SU2Mat) => if F e then zc * x else x) (fun e => by
      by_cases he : F e
      · simp only [he, if_true]; exact measurePreserving_mul_left su2Haar zc
      · simp only [he, if_false]; exact MeasurePreserving.id su2Haar)
  exact h

/-- Centre flips commute with replacing a link set (in particular a colour class) by a fresh
configuration that is itself flipped. -/
theorem flipOn_mixOn (C : Finset S.Edge) (U V : SpatialConfig S) :
    flipOn F (mixOn C U V) = mixOn C (flipOn F U) (flipOn F V) := by
  funext e; simp only [flipOn, mixOn]; split_ifs <;> rfl

end Flip

/-! ## Part A.3: centre symmetries of the periodic torus -/

section Torus

variable {L : ℕ} [NeZero L]

/-- Coordinate `i` of a torus site. -/
def coord (x : Fin L × Fin L × Fin L) (i : Fin 3) : Fin L := ![x.1, x.2.1, x.2.2] i

/-- Direction-`i` links crossing the plane `x_i = c`. -/
def centreSet (i : Fin 3) (c : Fin L) (e : (spatialTorus3D L).Edge) : Prop :=
  e.2 = i ∧ coord e.1 i = c

instance (i : Fin 3) (c : Fin L) : DecidablePred (centreSet (L := L) i c) := fun e => by
  unfold centreSet; infer_instance

/-- Every centre plane set meets every spatial plaquette evenly, for every `L`
(including the periodic seam). -/
theorem centreSet_plaqEven (i : Fin 3) (c : Fin L) :
    PlaqEven (spatialTorus3D L) (centreSet i c) := by
  intro p
  rcases p with ⟨⟨x, y, z⟩, d⟩
  fin_cases d <;> fin_cases i <;>
    simp [centreSet, coord, spatialTorus3D]

/-- The centre-even sector: invariance under every plane flip. -/
def CentreEven (f : SpatialConfig (spatialTorus3D L) → ℝ) : Prop :=
  ∀ (i : Fin 3) (c : Fin L) (U : SpatialConfig (spatialTorus3D L)),
    f (flipOn (centreSet i c) U) = f U

theorem spatialWilsonAction_centreEven :
    CentreEven (spatialWilsonAction (spatialTorus3D L)) := fun i c U =>
  spatialWilsonAction_flipOn _ (centreSet_plaqEven i c) U

/-- The site at position `k` on the straight line in direction `d` with transverse
coordinates `(u, v)`. -/
def linePt (d : Fin 3) (k u v : Fin L) : Fin L × Fin L × Fin L :=
  match d with
  | ⟨0, _⟩ => (k, u, v)
  | ⟨1, _⟩ => (u, k, v)
  | ⟨2, _⟩ => (u, v, k)

omit [NeZero L] in
lemma coord_linePt (d : Fin 3) (k u v : Fin L) : coord (linePt d k u v) d = k := by
  fin_cases d <;> rfl

/-- Holonomy of the straight periodic winding line in direction `d` at `(u, v)`. -/
def windingHol (d : Fin 3) (u v : Fin L) (U : SpatialConfig (spatialTorus3D L)) : SU2Mat :=
  ((List.finRange L).map fun k => U ((linePt d k u v, d) : (spatialTorus3D L).Edge)).prod

lemma prod_map_flip_once {α : Type*} [DecidableEq α] (f : α → SU2Mat) (c : α) :
    ∀ l : List α, l.Nodup → c ∈ l →
      (l.map fun k => if k = c then zc * f k else f k).prod = zc * (l.map f).prod
  | [], _, h => absurd h (List.not_mem_nil)
  | a :: t, hnd, hc => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases ha : a = c
    · subst ha
      have : (t.map fun k => if k = a then zc * f k else f k) = t.map f :=
        List.map_congr_left fun k hk => by
          rw [if_neg (fun h : k = a => hnd.1 (h ▸ hk))]
      rw [if_pos rfl, this, mul_assoc]
    · have hct : c ∈ t := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm ha
        · exact h
      rw [if_neg ha, prod_map_flip_once f c t hnd.2 hct, mul_negOne_mul]

theorem windingHol_centreFlip_same (d : Fin 3) (c u v : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    windingHol d u v (flipOn (centreSet d c) U) = zc * windingHol d u v U := by
  unfold windingHol
  have hmap : ((List.finRange L).map fun k =>
      flipOn (centreSet d c) U ((linePt d k u v, d) : (spatialTorus3D L).Edge)) =
      (List.finRange L).map fun k =>
        if k = c then zc * U ((linePt d k u v, d) : (spatialTorus3D L).Edge)
        else U ((linePt d k u v, d) : (spatialTorus3D L).Edge) := by
    refine List.map_congr_left fun k _ => ?_
    unfold flipOn
    have hiff : centreSet d c ((linePt d k u v, d) : (spatialTorus3D L).Edge) ↔ k = c := by
      unfold centreSet; simp [coord_linePt]
    by_cases hk : k = c
    · rw [if_pos (hiff.mpr hk), if_pos hk]
    · rw [if_neg (fun h => hk (hiff.mp h)), if_neg hk]
  rw [hmap]
  exact prod_map_flip_once (fun k => U ((linePt d k u v, d) : (spatialTorus3D L).Edge)) c
    (List.finRange L) (List.nodup_finRange L) (List.mem_finRange c)

theorem windingHol_centreFlip_other {i d : Fin 3} (hid : i ≠ d) (c u v : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    windingHol d u v (flipOn (centreSet i c) U) = windingHol d u v U := by
  unfold windingHol
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold flipOn centreSet
  rw [if_neg (fun h => hid (h.1.symm))]

/-- `½ Tr W` of a winding line is centre-odd. -/
theorem halfReTr_windingHol_centreFlip_same (d : Fin 3) (c u v : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    halfReTr (windingHol d u v (flipOn (centreSet d c) U)) = -halfReTr (windingHol d u v U) := by
  rw [windingHol_centreFlip_same, halfReTr_su2NegOne_mul]

/-- Product of the traces of two parallel winding lines. -/
def toronPair (d : Fin 3) (u v u' v' : Fin L) (U : SpatialConfig (spatialTorus3D L)) : ℝ :=
  halfReTr (windingHol d u v U) * halfReTr (windingHol d u' v' U)

theorem toronPair_centreEven (d : Fin 3) (u v u' v' : Fin L) :
    CentreEven (toronPair d u v u' v') := by
  intro i c U
  unfold toronPair
  by_cases hid : i = d
  · subst hid
    rw [halfReTr_windingHol_centreFlip_same, halfReTr_windingHol_centreFlip_same]; ring
  · rw [windingHol_centreFlip_other hid, windingHol_centreFlip_other hid]

/-- Index set of the toron coordinate: direction and two transverse positions. -/
abbrev ToronIdx (L : ℕ) : Type := Fin 3 × (Fin L × Fin L) × (Fin L × Fin L)

/-- All parallel-pair winding products: a centre-even function of the slice, which is a
zero-mode (toron) coordinate in the flat (zero-curvature) sector only. -/
def toronMap (U : SpatialConfig (spatialTorus3D L)) : ToronIdx L → ℝ :=
  fun j => toronPair j.1 j.2.1.1 j.2.1.2 j.2.2.1 j.2.2.2 U

theorem toronMap_centreEven (i : Fin 3) (c : Fin L) (U : SpatialConfig (spatialTorus3D L)) :
    toronMap (flipOn (centreSet i c) U) = toronMap U := by
  funext j; exact toronPair_centreEven _ _ _ _ _ i c U

lemma continuous_windingHol (d : Fin 3) (u v : Fin L) :
    Continuous (windingHol (L := L) d u v) := by
  unfold windingHol
  exact continuous_list_prod _ fun k _ => continuous_apply _

theorem continuous_toronMap : Continuous (toronMap (L := L)) := by
  refine continuous_pi fun j => ?_
  show Continuous fun U => toronPair j.1 j.2.1.1 j.2.1.2 j.2.2.1 j.2.2.2 U
  unfold toronPair
  exact (continuous_halfReTr.comp (continuous_windingHol _ _ _)).mul
    (continuous_halfReTr.comp (continuous_windingHol _ _ _))

theorem measurable_toronMap : Measurable (toronMap (L := L)) :=
  continuous_toronMap.measurable

/-- The zero-mode (toron) σ-algebra on the periodic slice. -/
abbrev toronSigma : MeasurableSpace (SpatialConfig (spatialTorus3D L)) :=
  MeasurableSpace.comap (toronMap (L := L)) inferInstance

theorem toronSigma_le : (toronSigma (L := L)) ≤ (inferInstance : MeasurableSpace _) :=
  (measurable_toronMap (L := L)).comap_le

/-- Generic law of total variance (Mathlib `integral_condVar_add_variance_condExp`) for the
σ-algebra `toronSigma`, valid for any probability law on the periodic slice (so applicable to
the vacuum law `π`).  No Wilson-specific content. -/
theorem toron_total_variance (μ : Measure (SpatialConfig (spatialTorus3D L)))
    [IsProbabilityMeasure μ] {f : SpatialConfig (spatialTorus3D L) → ℝ} (hf : MemLp f 2 μ) :
    μ[Var[f; μ | toronSigma]] + Var[μ[f | toronSigma]; μ] = Var[f; μ] :=
  integral_condVar_add_variance_condExp toronSigma_le hf

end Torus

/-! ## Part B: abstract soft/hard decomposition with explicit coupling (ABSTRACT) -/

/-- **Abstract two-scale decomposition.**  `V = V_hard + V_soft` (total variance split),
`γ₁ V_hard ≤ D` (non-zero-mode / conditional estimate), `γ₀ V_soft ≤ D₀` (zero-mode quotient
estimate for `E[f | zero modes]` with its own Dirichlet form `D₀`), and the explicit coupling
`D₀ ≤ 2 D + 2 K V_hard`.  Then `γ₀ γ₁ V ≤ (γ₀ + 2 γ₁ + 2 K) D`, i.e.
`κ ≥ γ₀ γ₁ / (γ₀ + 2 γ₁ + 2 K)`. -/
theorem soft_hard_split {V Vh Vs D D₀ γ₀ γ₁ K : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁)
    (hK : 0 ≤ K) (hsplit : Vh + Vs = V) (hhard : γ₁ * Vh ≤ D)
    (hsoft : γ₀ * Vs ≤ D₀) (hcouple : D₀ ≤ 2 * D + 2 * K * Vh) :
    γ₀ * γ₁ * V ≤ (γ₀ + 2 * γ₁ + 2 * K) * D := by
  have h1 : γ₀ * γ₁ * Vs ≤ γ₁ * (2 * D + 2 * K * Vh) := by nlinarith
  have h2 : γ₁ * (2 * K * Vh) ≤ 2 * K * D := by nlinarith
  have h3 : γ₀ * (γ₁ * Vh) ≤ γ₀ * D := mul_le_mul_of_nonneg_left hhard hγ₀.le
  rw [← hsplit]; nlinarith

/-- **Order of limits behind the RS-4 obstruction (conditional, abstract).**  Along a mesh
`a → 0⁺` with box side `L(a) = ⌈ℓ/a⌉₊` (fixed physical side `ℓ`), suppose the colour coercivity
satisfies `κ(a) · v₀ · β(a) · L(a) ≤ K` (this is the heat-bath move bound `E_R(Φ) ≤ K/(β L)` for a
zero-mode observable `Φ` combined with a non-degenerate spread `Var Φ ≥ v₀`; both are
HYPOTHESES) and `β(a) → ∞`.  Then `κ(a) = o(a)`: for every `c > 0`, eventually `κ(a) < c a`. -/
theorem fixedBox_kappa_little_o {κ β : ℝ → ℝ} {K ℓ v₀ : ℝ} (hK : 0 ≤ K) (hℓ : 0 < ℓ)
    (hv : 0 < v₀) (hβ : Tendsto β (𝓝[>] 0) atTop)
    (hbound : ∀ᶠ a in 𝓝[>] 0, κ a * v₀ * β a * (⌈ℓ / a⌉₊ : ℝ) ≤ K) :
    ∀ c : ℝ, 0 < c → ∀ᶠ a in 𝓝[>] 0, κ a < c * a := by
  intro c hc
  have hbig : ∀ᶠ a in 𝓝[>] 0, K / (c * ℓ * v₀) + 1 ≤ β a := hβ.eventually_ge_atTop _
  have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  filter_upwards [hbig, hpos, hbound] with a hba ha hb
  have hcl : 0 < c * ℓ * v₀ := by positivity
  have hβpos : 0 < β a := lt_of_lt_of_le (by positivity) hba
  have hceil : ℓ / a ≤ (⌈ℓ / a⌉₊ : ℝ) := Nat.le_ceil _
  have hLpos : 0 < (⌈ℓ / a⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hceil
  by_contra hcon'
  have hcon : c * a ≤ κ a := not_lt.mp hcon'
  -- κ a ≥ c a > 0, so κ v₀ β L ≥ c a v₀ β (ℓ / a) = c ℓ v₀ β > K
  have hκpos : 0 ≤ κ a := le_trans (by positivity) hcon
  have e1 : c * a * v₀ * β a * (ℓ / a) ≤ κ a * v₀ * β a * (⌈ℓ / a⌉₊ : ℝ) := by
    have := mul_le_mul hcon hceil (by positivity) hκpos
    have hvβ : 0 < v₀ * β a := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hvβ.le]
  have e2 : c * a * v₀ * β a * (ℓ / a) = c * ℓ * v₀ * β a := by field_simp
  have e3 : K < c * ℓ * v₀ * β a := by
    have : K / (c * ℓ * v₀) < β a := by linarith
    rwa [div_lt_iff₀ hcl, mul_comm] at this
  linarith

/-! ## Part C: Gaussian calibration controls -/

section Gaussian

open Real MathIR.YM.BridgeOneMaxwellChain MathIR.YM.SU2GeneralLBlockAxialCoercivity

/-- Periodic chain (one Maxwell mode, energy `E > 0`, `n` slices): `(1/(2 cosh E)) / G(0)`
equals `tanh E · tanh(nE/2)`, where `G(0)` is the marginal slice variance.
Unproved remark: `1/(2 cosh E)` (the inverse diagonal of `chainOp`) is the variance of a slice
given both time neighbours; this reading is not formalized and is meaningful only for `n ≥ 3`. -/
theorem chain_condVar_ratio (n : ℕ) [NeZero n] {E : ℝ} (hE : 0 < E) :
    (1 / (2 * cosh E)) / periodicGreen n E 0 = tanh E * tanh (n * E / 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs : 0 < sinh E := sinh_pos_iff.mpr hE
  have hsn : 0 < sinh (n * E / 2) := sinh_pos_iff.mpr (by positivity)
  have hc : 0 < cosh E := cosh_pos E
  have hcn : 0 < cosh (n * E / 2) := cosh_pos _
  rw [periodicGreen_zero, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  field_simp

/-- The Gaussian per-mode quotient is at most the mode energy: it vanishes with `E`, so the
non-compact Gaussian zero mode (`E = 0`) carries no coercivity. -/
theorem chain_condVar_ratio_le (n : ℕ) [NeZero n] {E : ℝ} (hE : 0 < E) :
    (1 / (2 * cosh E)) / periodicGreen n E 0 ≤ E := by
  rw [chain_condVar_ratio n hE]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 : tanh E ≤ E := by
    rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos E)]
    -- sinh E ≤ E cosh E for E ≥ 0
    have key : ∀ x : ℝ, 0 ≤ x → sinh x ≤ x * cosh x := by
      intro x hx
      have hmono : MonotoneOn (fun y => y * cosh y - sinh y) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_id.mul continuous_cosh |>.sub continuous_sinh).continuousOn
        · intro y _
          exact ((differentiableAt_id.mul (differentiable_cosh y)).sub
            (differentiable_sinh y)).differentiableWithinAt
        · intro y hy
          rw [interior_Ici] at hy
          have : deriv (fun y => y * cosh y - sinh y) y = y * sinh y := by
            have hd : HasDerivAt (fun y => y * cosh y - sinh y)
                (1 * cosh y + y * sinh y - cosh y) y :=
              ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
            rw [hd.deriv]; ring
          rw [this]
          exact mul_nonneg (le_of_lt hy) (sinh_nonneg_iff.mpr (le_of_lt hy))
      have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
      simp at this
      linarith
    exact key E hE.le
  have h2 : tanh (n * E / 2) ≤ 1 := (tanh_lt_one _).le
  have h3 : 0 ≤ tanh E := by
    rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_pos_iff.mpr hE).le (cosh_pos E).le
  calc tanh E * tanh (n * E / 2) ≤ tanh E * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = tanh E := mul_one _
    _ ≤ E := h1

/-- Dirichlet column of even length `L = 2k` with stiffness `β` (the vertical columns of
`Box4 L`): the conditional variance of the midpoint given its two neighbours is `1/(2β)`.
Divided by the exact midpoint Green variance it is `2/L`; divided by the box Poincaré bound
`L²/(4β)` it is `2/L²`, smaller by exactly one factor `L`. -/
theorem column_slice_vs_poincare (k : ℕ) (hk : 1 ≤ k) {β : ℝ} (hβ : 0 < β) :
    (1 / (2 * β)) / midpointGreenVar (2 * k) β = 2 / ((2 * k : ℕ) : ℝ) ∧
    (1 / (2 * β)) / (((2 * k : ℕ) : ℝ) ^ 2 / (4 * β)) =
      (1 / ((2 * k : ℕ) : ℝ)) * (2 / ((2 * k : ℕ) : ℝ)) := by
  have hkpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 < 2 * k := by omega
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · rw [midpointGreenVar_even k hk hβ]
    field_simp
    ring
  · field_simp
    ring

end Gaussian

end

/-! ## Axiom audit -/

#print axioms plaqHolonomy_flipOn
#print axioms spatialWilsonAction_flipOn
#print axioms interSliceKinetic_flipOn
#print axioms wilsonTransferKernel_flipOn
#print axioms measurePreserving_flipOn
#print axioms flipOn_mixOn
#print axioms flipOn_flipOn
#print axioms centreSet_plaqEven
#print axioms spatialWilsonAction_centreEven
#print axioms windingHol_centreFlip_same
#print axioms windingHol_centreFlip_other
#print axioms halfReTr_windingHol_centreFlip_same
#print axioms toronPair_centreEven
#print axioms toronMap_centreEven
#print axioms measurable_toronMap
#print axioms toron_total_variance
#print axioms soft_hard_split
#print axioms fixedBox_kappa_little_o
#print axioms chain_condVar_ratio
#print axioms chain_condVar_ratio_le
#print axioms column_slice_vs_poincare

end MathIR.YM.BridgeOneSoftModes
