/-
  MathIR/YM/R2ZeroModeCoordinate.lean
  -----------------------------------
  Bridge round 2, lane MIDDLE-Z, 2026-12-01.  `leanprover/lean4:v4.32.0`, Mathlib.

  A smeared, box-averaged, gauge-invariant, centre-even zero-mode coordinate `Z` on the actual
  slice configuration space `SpatialConfig (spatialTorus3D L)` of
  `CanonicalTransferOperatorVacuum`.

  Construction.
  * Part 1 (any `SpatialSlice`).  The link field is viewed as a matrix field
    `M : S.Edge → Matrix (Fin 2) (Fin 2) ℂ`.  One step of *unprojected* linear APE smearing,
    `smearStep α M e = (1 − α) M e + (α / nInc e) Σ_{(p,i) : p_i = e} staple_i(p)(M)`,
    where the staple of position `i` of plaquette `p` is the ordered product of the other three
    edges of `p` (with `star` in place of the inverse), running from `src e` to `dst e`, and
    `nInc e` is the number of (plaquette, position) incidences of `e`.  No projection back to
    `SU(2)` is made, so the map is a polynomial in the link entries (continuous everywhere).
    - `smearStep_gauge` / `smearN_gauge`: gauge covariance
      `M(g·U) e = g(src e) · M(U) e · g(dst e)ᴴ`, for every iterate.
    - `smearStep_flip` / `smearN_flip`: for every plaquette-even link set `F`,
      smearing commutes with `M e ↦ −M e` on `F` (sign covariance under centre flips).
    - `continuous_smearN`.
  * Part 2 (periodic torus `spatialTorus3D L`).
    - `lineProd d u v M`: ordered product of the smeared field along the closed straight line
      in direction `d` at transverse position `(u, v)`.
    - `lineProd_gauge`: conjugation by the gauge transformation at the base point
      (telescoping, closed line).  `lineProd_flip_same`: the plane flip transverse to the line
      multiplies it by `−1`; `lineProd_flip_other`: other flips leave it unchanged.
    - `zeroModeZ n α U : Fin 3 → ℝ`,
      `Z_d = L⁻² Σ_{u,v} (½ Re Tr lineProd d u v (smearN n α (linkField U)))²`.
    - `zeroModeZ_gaugeInvariant`, `zeroModeZ_centreEven`, `continuous_zeroModeZ`,
      `measurable_zeroModeZ`.
  * Part 3 (flat configurations).  For a constant configuration `U_(x,d) = h_d` with pairwise
    commuting `h_d`, every smearing step is the identity (`smearN_flatConst`), and
    `Z_d = (½ Re Tr h_d^L)²` (`zeroModeZ_flatConst`).  In particular `Z = (1,1,1)` on the trivial
    configuration and `Z_0 = 0` on the abelian toron `h_0 = diag(e^{iπ/(2L)}, e^{−iπ/(2L)})`,
    `h_1 = h_2 = 1` (`zeroModeZ_trivial`, `zeroModeZ_abelianQuarter`).
  * Part 4 (non-degeneracy at a fixed lattice).  `Z_0` is not constant (`zeroModeZ_not_const`,
    a POINTWISE statement: two flat configurations with different values); a.e.
    non-constancy under `sliceHaar` follows from `haar_spread_pos` (continuity plus full
    support of Haar), not from `zeroModeZ_not_const` alone.  For every `PrincipalEigenpair E` the
    vacuum law `π = ψ₀² · sliceHaar` gives `∫ (Z_0 − c)² dπ ≥ m_ψ² ∫ (Z_0 − c)² dHaar`
    for every constant `c` (`vacuum_spread_ge_haar_spread`), and that Haar spread is
    strictly positive (`haar_spread_pos`).  This is H_V at ONE fixed `(β, L)`, with a
    constant `m_ψ(β, L)² · v_Haar(L)` that is NOT uniform as `a → 0`.

  * Part 5 (based cross invariants, relative orientation).  `lineAt d x M` is the smeared closed
    line in direction `d` based at the site `x` (gauge covariance by conjugation at `x`, sign
    under the transverse plane flip).  `zeroModeY n α U j = L⁻³ Σ_x ½ReTr P_d(x) · ½ReTr P_e(x) ·
    ½ReTr(P_d(x) P_e(x))`, `(d, e) = (j+1, j+2)`; `zeroModeFull = (zeroModeZ, zeroModeY)` is
    continuous, measurable, gauge-invariant and centre-even.  On abelian torons
    `U_(x,d) = su2Torus(φ_d/L)`: `Z_d = cos²φ_d`, `Y_j = cos φ_d cos φ_e cos(φ_d + φ_e)`;
    `orientation_separated`: the torons with angles `(π/4, ±π/4, 0)` have equal `Z` and
    different `Y_2` (`0` vs `1/2`).

  classification: derived_lemma; Category A infrastructure on the actual slice objects.
  Classical.  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - No uniform-in-`a` lower bound on the vacuum spread of `Z` (H_V in its uniform form is
    open; the fixed-lattice constant degrades with `m_ψ(β, L)`).
  - No continuum limit of `Z`: unprojected smearing with a fixed number of steps does not
    remove the perimeter self-energy of the line products; the physically renormalized version
    needs `n(a) ≍ (ρ/a)²` steps (or gradient flow) and is a physics input, not proved.
  - `Z` alone is not injective on the centre-even flat quotient (it identifies single-axis
    reflections); `(Z, Y)` separates the abelian-toron orbits of `W ⋉ ℤ₂³` only by the written
    argument of the report (the kernel-checked part is the value formulas and one separating
    pair).  Off the flat sector no completeness claim is made.
  - No statement about the transfer operator or H2 (see `R2ZeroModeH2.lean`).
-/
import MathIR.YM.BridgeOneSoftModes
import MathIR.YM.SU2UnconditionalPerronFrobeniusAndOSGap

set_option maxHeartbeats 800000
set_option autoImplicit false

namespace MathIR.YM.R2ZeroModeCoordinate

open MeasureTheory Filter
open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.Bridge.CompactGroupOSInstantiation
open MathIR.YM.BridgeOneSoftModes

noncomputable section

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ

/-! ## Part 1: unprojected linear smearing on any slice -/

section Smear

variable {S : SpatialSlice}

/-- Matrix-valued link fields. -/
abbrev MatField (S : SpatialSlice) : Type := S.Edge → Mat2

/-- The link field of a configuration. -/
def linkField (U : SpatialConfig S) : MatField S := fun e => (U e).val

/-- Gauge action on matrix fields: `(g·M) e = g(src e) M e g(dst e)ᴴ`. -/
def gaugeField (g : GaugeGroup S) (M : MatField S) : MatField S :=
  fun e => (g (S.src e)).val * M e * star (g (S.dst e)).val

/-- Sign flip on matrix fields. -/
def flipField (F : S.Edge → Prop) [DecidablePred F] (M : MatField S) : MatField S :=
  fun e => if F e then -M e else M e

lemma linkField_gaugeAct (g : GaugeGroup S) (U : SpatialConfig S) :
    linkField (gaugeAct S g U) = gaugeField g (linkField U) := rfl

lemma linkField_flipOn (F : S.Edge → Prop) [DecidablePred F] (U : SpatialConfig S) :
    linkField (flipOn F U) = flipField F (linkField U) := by
  funext e
  unfold linkField flipField flipOn
  split_ifs
  · change -(1 : Mat2) * (U e).val = -(U e).val
    simp
  · rfl

/-- Staples: the path through the other three edges of `p`, from `src (p_i p)` to
`dst (p_i p)`. -/
def staple0 (M : MatField S) (p : S.Plaq) : Mat2 := M (S.p3 p) * M (S.p2 p) * star (M (S.p1 p))
def staple1 (M : MatField S) (p : S.Plaq) : Mat2 := star (M (S.p0 p)) * M (S.p3 p) * M (S.p2 p)
def staple2 (M : MatField S) (p : S.Plaq) : Mat2 := star (M (S.p3 p)) * M (S.p0 p) * M (S.p1 p)
def staple3 (M : MatField S) (p : S.Plaq) : Mat2 := M (S.p0 p) * M (S.p1 p) * star (M (S.p2 p))

/-- Sum of all staples of `e`. -/
def stapleSum (M : MatField S) (e : S.Edge) : Mat2 :=
  (∑ p ∈ Finset.univ.filter (fun p => S.p0 p = e), staple0 M p) +
  (∑ p ∈ Finset.univ.filter (fun p => S.p1 p = e), staple1 M p) +
  (∑ p ∈ Finset.univ.filter (fun p => S.p2 p = e), staple2 M p) +
  (∑ p ∈ Finset.univ.filter (fun p => S.p3 p = e), staple3 M p)

/-- Number of (plaquette, position) incidences of `e`. -/
def nInc (e : S.Edge) : ℝ :=
  ((Finset.univ.filter (fun p => S.p0 p = e)).card +
    (Finset.univ.filter (fun p => S.p1 p = e)).card +
    (Finset.univ.filter (fun p => S.p2 p = e)).card +
    (Finset.univ.filter (fun p => S.p3 p = e)).card : ℕ)

/-- One step of unprojected linear APE smearing with parameter `α`. -/
def smearStep (α : ℝ) (M : MatField S) : MatField S :=
  fun e => (1 - α) • M e + (α / nInc e) • stapleSum M e

/-- `n` smearing steps. -/
def smearN (n : ℕ) (α : ℝ) : MatField S → MatField S := (smearStep α)^[n]

/-! ### Gauge covariance -/

section Gauge

variable (g : GaugeGroup S)

private lemma cancel_left (x : S.Site) (Y : Mat2) :
    star (g x).val * ((g x).val * Y) = Y := by
  rw [← Matrix.mul_assoc, (g x).unitary_left, Matrix.one_mul]

lemma staple0_gauge (M : MatField S) (p : S.Plaq) :
    staple0 (gaugeField g M) p =
      (g (S.src (S.p0 p))).val * staple0 M p * star (g (S.dst (S.p0 p))).val := by
  unfold staple0 gaugeField
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [← S.loop23 p, cancel_left, S.loop12 p, cancel_left, S.loop30 p, S.loop01 p]

lemma staple1_gauge (M : MatField S) (p : S.Plaq) :
    staple1 (gaugeField g M) p =
      (g (S.src (S.p1 p))).val * staple1 M p * star (g (S.dst (S.p1 p))).val := by
  unfold staple1 gaugeField
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [S.loop30 p, cancel_left, ← S.loop23 p, cancel_left, S.loop01 p, S.loop12 p]

lemma staple2_gauge (M : MatField S) (p : S.Plaq) :
    staple2 (gaugeField g M) p =
      (g (S.src (S.p2 p))).val * staple2 M p * star (g (S.dst (S.p2 p))).val := by
  unfold staple2 gaugeField
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [S.loop30 p, cancel_left, S.loop01 p, cancel_left, S.loop23 p, S.loop12 p]

lemma staple3_gauge (M : MatField S) (p : S.Plaq) :
    staple3 (gaugeField g M) p =
      (g (S.src (S.p3 p))).val * staple3 M p * star (g (S.dst (S.p3 p))).val := by
  unfold staple3 gaugeField
  simp only [star_mul, star_star, Matrix.mul_assoc]
  rw [S.loop01 p, cancel_left, S.loop12 p, cancel_left, S.loop30 p, S.loop23 p]

private lemma conj_sum {ι : Type*} (s : Finset ι) (A B : Mat2) (f : ι → Mat2) :
    A * (∑ i ∈ s, f i) * B = ∑ i ∈ s, A * f i * B := by
  rw [Matrix.mul_sum, Matrix.sum_mul]

lemma stapleSum_gauge (M : MatField S) (e : S.Edge) :
    stapleSum (gaugeField g M) e =
      (g (S.src e)).val * stapleSum M e * star (g (S.dst e)).val := by
  unfold stapleSum
  simp only [Matrix.mul_add, Matrix.add_mul, conj_sum]
  congr 1; congr 1; congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h := (Finset.mem_filter.mp hp).2; subst h; exact staple0_gauge g M p
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h := (Finset.mem_filter.mp hp).2; subst h; exact staple1_gauge g M p
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h := (Finset.mem_filter.mp hp).2; subst h; exact staple2_gauge g M p
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h := (Finset.mem_filter.mp hp).2; subst h; exact staple3_gauge g M p

theorem smearStep_gauge (α : ℝ) (M : MatField S) :
    smearStep α (gaugeField g M) = gaugeField g (smearStep α M) := by
  funext e
  unfold smearStep
  rw [stapleSum_gauge]
  unfold gaugeField
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem smearN_gauge (n : ℕ) (α : ℝ) (M : MatField S) :
    smearN n α (gaugeField g M) = gaugeField g (smearN n α M) := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    unfold smearN at *
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, smearStep_gauge, ih]

end Gauge

/-! ### Sign covariance under plaquette-even flips -/

section FlipSec

variable (F : S.Edge → Prop) [DecidablePred F]

lemma staple0_flip (hF : PlaqEven S F) (M : MatField S) (p : S.Plaq) :
    staple0 (flipField F M) p = if F (S.p0 p) then -staple0 M p else staple0 M p := by
  obtain ⟨h02, h13⟩ := hF p
  unfold staple0 flipField
  by_cases h0 : F (S.p0 p) <;> by_cases h1 : F (S.p1 p)
  · simp [h0, h1, h02.mp h0, h13.mp h1]
  · have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h02.mp h0, h3]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    simp [h0, h1, h2, h13.mp h1]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h2, h3]

lemma staple1_flip (hF : PlaqEven S F) (M : MatField S) (p : S.Plaq) :
    staple1 (flipField F M) p = if F (S.p1 p) then -staple1 M p else staple1 M p := by
  obtain ⟨h02, h13⟩ := hF p
  unfold staple1 flipField
  by_cases h0 : F (S.p0 p) <;> by_cases h1 : F (S.p1 p)
  · simp [h0, h1, h02.mp h0, h13.mp h1]
  · have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h02.mp h0, h3]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    simp [h0, h1, h2, h13.mp h1]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h2, h3]

lemma staple2_flip (hF : PlaqEven S F) (M : MatField S) (p : S.Plaq) :
    staple2 (flipField F M) p = if F (S.p2 p) then -staple2 M p else staple2 M p := by
  obtain ⟨h02, h13⟩ := hF p
  unfold staple2 flipField
  by_cases h0 : F (S.p0 p) <;> by_cases h1 : F (S.p1 p)
  · simp [h0, h1, h02.mp h0, h13.mp h1]
  · have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h02.mp h0, h3]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    simp [h0, h1, h2, h13.mp h1]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h2, h3]

lemma staple3_flip (hF : PlaqEven S F) (M : MatField S) (p : S.Plaq) :
    staple3 (flipField F M) p = if F (S.p3 p) then -staple3 M p else staple3 M p := by
  obtain ⟨h02, h13⟩ := hF p
  unfold staple3 flipField
  by_cases h0 : F (S.p0 p) <;> by_cases h1 : F (S.p1 p)
  · simp [h0, h1, h02.mp h0, h13.mp h1]
  · have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h02.mp h0, h3]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    simp [h0, h1, h2, h13.mp h1]
  · have h2 : ¬ F (S.p2 p) := fun h => h0 (h02.mpr h)
    have h3 : ¬ F (S.p3 p) := fun h => h1 (h13.mpr h)
    simp [h0, h1, h2, h3]

lemma stapleSum_flip (hF : PlaqEven S F) (M : MatField S) (e : S.Edge) :
    stapleSum (flipField F M) e = if F e then -stapleSum M e else stapleSum M e := by
  have key : ∀ (P : S.Plaq → Prop) [DecidablePred P] (st st' : S.Plaq → Mat2),
      (∀ p, P p → st' p = if F e then -st p else st p) →
      ∑ p ∈ Finset.univ.filter P, st' p = if F e then -∑ p ∈ Finset.univ.filter P, st p
        else ∑ p ∈ Finset.univ.filter P, st p := by
    intro P _ st st' h
    rw [Finset.sum_congr rfl fun p hp => h p (Finset.mem_filter.mp hp).2]
    split_ifs <;> simp [Finset.sum_neg_distrib]
  unfold stapleSum
  rw [key _ (staple0 M) (staple0 (flipField F M)) fun p hp => by rw [staple0_flip F hF, hp],
    key _ (staple1 M) (staple1 (flipField F M)) fun p hp => by rw [staple1_flip F hF, hp],
    key _ (staple2 M) (staple2 (flipField F M)) fun p hp => by rw [staple2_flip F hF, hp],
    key _ (staple3 M) (staple3 (flipField F M)) fun p hp => by rw [staple3_flip F hF, hp]]
  split_ifs <;> abel

theorem smearStep_flip (hF : PlaqEven S F) (α : ℝ) (M : MatField S) :
    smearStep α (flipField F M) = flipField F (smearStep α M) := by
  funext e
  unfold smearStep
  rw [stapleSum_flip F hF]
  unfold flipField
  split_ifs
  · rw [smul_neg, smul_neg, neg_add]
  · rfl

theorem smearN_flip (hF : PlaqEven S F) (n : ℕ) (α : ℝ) (M : MatField S) :
    smearN n α (flipField F M) = flipField F (smearN n α M) := by
  induction n generalizing M with
  | zero => rfl
  | succ n ih =>
    unfold smearN at *
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, smearStep_flip F hF, ih]

end FlipSec

/-! ### Continuity -/

lemma continuous_linkField : Continuous (linkField (S := S)) :=
  continuous_pi fun e => continuous_su2Mat_val.comp (continuous_apply e)

lemma continuous_smearStep (α : ℝ) : Continuous (smearStep (S := S) α) := by
  refine continuous_pi fun e => ?_
  unfold smearStep stapleSum staple0 staple1 staple2 staple3
  have hc : ∀ e', Continuous fun M : MatField S => M e' := fun e' => continuous_apply e'
  refine ((hc e).const_smul (1 - α)).add (Continuous.const_smul (c := α / nInc e) ?_)
  refine (((continuous_finsetSum _ fun p _ => ?_).add (continuous_finsetSum _ fun p _ => ?_)).add
    (continuous_finsetSum _ fun p _ => ?_)).add (continuous_finsetSum _ fun p _ => ?_)
  · exact ((hc _).mul (hc _)).mul (hc _).star
  · exact ((hc _).star.mul (hc _)).mul (hc _)
  · exact ((hc _).star.mul (hc _)).mul (hc _)
  · exact ((hc _).mul (hc _)).mul (hc _).star

lemma continuous_smearN (n : ℕ) (α : ℝ) : Continuous (smearN (S := S) n α) :=
  (continuous_smearStep α).iterate n

end Smear

/-! ## Part 2: smeared winding lines and `Z` on the periodic torus -/

section Torus

open Fin.NatCast

variable {L : ℕ} [NeZero L]

/-- The `k`-th edge (`k : ℕ`, read mod `L`) of the straight line in direction `d` at
transverse position `(u, v)`. -/
def lineEdge (d : Fin 3) (k : ℕ) (u v : Fin L) : (spatialTorus3D L).Edge :=
  (linePt d (k : Fin L) u v, d)

lemma src_lineEdge (d : Fin 3) (k : ℕ) (u v : Fin L) :
    (spatialTorus3D L).src (lineEdge d k u v) = linePt d (k : Fin L) u v := rfl

lemma dst_lineEdge (d : Fin 3) (k : ℕ) (u v : Fin L) :
    (spatialTorus3D L).dst (lineEdge d k u v) = linePt d ((k + 1 : ℕ) : Fin L) u v := by
  rw [Nat.cast_succ]
  fin_cases d <;> rfl

/-- Ordered product of a matrix field along the closed line (base point `linePt d 0 u v`). -/
def lineProd (d : Fin 3) (u v : Fin L) (M : MatField (spatialTorus3D L)) : Mat2 :=
  ((List.range L).map fun k => M (lineEdge d k u v)).prod

/-- Telescoping of conjugated products. -/
lemma telescope (G A : ℕ → Mat2) (hG : ∀ k, star (G k) * G k = 1)
    (hG0 : G 0 * star (G 0) = 1) :
    ∀ m : ℕ, ((List.range m).map fun k => G k * A k * star (G (k + 1))).prod =
      G 0 * ((List.range m).map A).prod * star (G m)
  | 0 => by simp [hG0]
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.prod_append, List.prod_append,
      telescope G A hG hG0 m]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (G m)) (G m), hG, Matrix.one_mul]

theorem lineProd_gauge (g : GaugeGroup (spatialTorus3D L)) (d : Fin 3) (u v : Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineProd d u v (gaugeField g M) =
      (g (linePt d 0 u v)).val * lineProd d u v M * star (g (linePt d 0 u v)).val := by
  set G : ℕ → Mat2 := fun k => (g (linePt d (k : Fin L) u v)).val with hGdef
  have hmap : ((List.range L).map fun k => gaugeField g M (lineEdge d k u v)) =
      (List.range L).map fun k => G k * M (lineEdge d k u v) * star (G (k + 1)) := by
    refine List.map_congr_left fun k _ => ?_
    unfold gaugeField
    rw [src_lineEdge, dst_lineEdge]
  unfold lineProd
  rw [hmap, telescope G (fun k => M (lineEdge d k u v)) (fun k => (g _).unitary_left)
    ((g _).unitary_right) L]
  have hL : ((L : ℕ) : Fin L) = 0 := by simp
  simp only [hGdef, hL, Nat.cast_zero]

/-- Half real trace of a `2 × 2` complex matrix. -/
def halfRe (X : Mat2) : ℝ := (Matrix.trace X).re / 2

lemma halfRe_conj (g : SU2Mat) (X : Mat2) : halfRe (g.val * X * star g.val) = halfRe X := by
  unfold halfRe
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.unitary_left, Matrix.one_mul]

lemma halfRe_neg (X : Mat2) : halfRe (-X) = -halfRe X := by
  unfold halfRe; rw [Matrix.trace_neg, Complex.neg_re]; ring

lemma continuous_halfRe : Continuous halfRe :=
  (Complex.continuous_re.comp (continuous_id.matrix_trace)).div_const _

lemma continuous_lineProd (d : Fin 3) (u v : Fin L) :
    Continuous (lineProd (L := L) d u v) := by
  unfold lineProd
  exact continuous_list_prod _ fun k _ => continuous_apply _

lemma prod_neg_once (f : ℕ → Mat2) (c : ℕ) :
    ∀ l : List ℕ, l.Nodup → c ∈ l →
      (l.map fun k => if k = c then -f k else f k).prod = -(l.map f).prod
  | [], _, h => absurd h List.not_mem_nil
  | a :: t, hnd, hc => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons]
    by_cases ha : a = c
    · subst ha
      have : (t.map fun k => if k = a then -f k else f k) = t.map f :=
        List.map_congr_left fun k hk => by
          rw [if_neg (fun h : k = a => hnd.1 (h ▸ hk))]
      rw [if_pos rfl, this, Matrix.neg_mul]
    · have hct : c ∈ t := by
        rcases List.mem_cons.mp hc with h | h
        · exact absurd h.symm ha
        · exact h
      rw [if_neg ha, prod_neg_once f c t hnd.2 hct, Matrix.mul_neg]

theorem lineProd_flip_same (d : Fin 3) (c u v : Fin L) (M : MatField (spatialTorus3D L)) :
    lineProd d u v (flipField (centreSet d c) M) = -lineProd d u v M := by
  unfold lineProd
  have hmap : ((List.range L).map fun k => flipField (centreSet d c) M (lineEdge d k u v)) =
      (List.range L).map fun k =>
        if k = c.val then -M (lineEdge d k u v) else M (lineEdge d k u v) := by
    refine List.map_congr_left fun k hk => ?_
    have hkL : k < L := List.mem_range.mp hk
    have hiff : centreSet d c (lineEdge d k u v) ↔ k = c.val := by
      unfold centreSet lineEdge
      simp only [coord_linePt, true_and]
      constructor
      · intro h
        have := congrArg Fin.val h
        rwa [Fin.val_natCast, Nat.mod_eq_of_lt hkL] at this
      · intro h
        apply Fin.ext
        rw [Fin.val_natCast, Nat.mod_eq_of_lt hkL, h]
    unfold flipField
    by_cases h : k = c.val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [hmap]
  exact prod_neg_once (fun k => M (lineEdge d k u v)) c.val (List.range L) List.nodup_range
    (List.mem_range.mpr c.isLt)

theorem lineProd_flip_other {i d : Fin 3} (hid : i ≠ d) (c u v : Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineProd d u v (flipField (centreSet i c) M) = lineProd d u v M := by
  unfold lineProd
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold flipField centreSet lineEdge
  rw [if_neg (fun h => hid h.1.symm)]

/-- Smeared winding-line value `½ Re Tr P_d(u, v)` after `n` smearing steps. -/
def lineVal (n : ℕ) (α : ℝ) (d : Fin 3) (u v : Fin L) (U : SpatialConfig (spatialTorus3D L)) : ℝ :=
  halfRe (lineProd d u v (smearN n α (linkField U)))

/-- **The smeared, box-averaged zero-mode coordinate**
`Z_d(U) = L⁻² Σ_{u,v} (½ Re Tr P_d(u, v))²`, `d = 0, 1, 2`. -/
def zeroModeZ (n : ℕ) (α : ℝ) (U : SpatialConfig (spatialTorus3D L)) : Fin 3 → ℝ :=
  fun d => (1 / (L : ℝ) ^ 2) * ∑ uv : Fin L × Fin L, (lineVal n α d uv.1 uv.2 U) ^ 2

theorem lineVal_gaugeInvariant (n : ℕ) (α : ℝ) (d : Fin 3) (u v : Fin L)
    (g : GaugeGroup (spatialTorus3D L)) (U : SpatialConfig (spatialTorus3D L)) :
    lineVal n α d u v (gaugeAct (spatialTorus3D L) g U) = lineVal n α d u v U := by
  unfold lineVal
  rw [linkField_gaugeAct, smearN_gauge, lineProd_gauge, halfRe_conj]

theorem zeroModeZ_gaugeInvariant (n : ℕ) (α : ℝ) (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) :
    zeroModeZ n α (gaugeAct (spatialTorus3D L) g U) = zeroModeZ n α U := by
  funext d
  unfold zeroModeZ
  simp only [lineVal_gaugeInvariant]

theorem lineVal_flip_same (n : ℕ) (α : ℝ) (d : Fin 3) (c u v : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    lineVal n α d u v (flipOn (centreSet d c) U) = -lineVal n α d u v U := by
  unfold lineVal
  rw [linkField_flipOn, smearN_flip _ (centreSet_plaqEven d c), lineProd_flip_same, halfRe_neg]

theorem lineVal_flip_other {i d : Fin 3} (hid : i ≠ d) (n : ℕ) (α : ℝ) (c u v : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    lineVal n α d u v (flipOn (centreSet i c) U) = lineVal n α d u v U := by
  unfold lineVal
  rw [linkField_flipOn, smearN_flip _ (centreSet_plaqEven i c), lineProd_flip_other hid]

/-- **`Z` is centre-even**: invariant under every plane flip of the periodic slice. -/
theorem zeroModeZ_centreEven (n : ℕ) (α : ℝ) (i : Fin 3) (c : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    zeroModeZ n α (flipOn (centreSet i c) U) = zeroModeZ n α U := by
  funext d
  unfold zeroModeZ
  congr 1
  refine Finset.sum_congr rfl fun uv _ => ?_
  by_cases hid : i = d
  · subst hid; rw [lineVal_flip_same]; ring
  · rw [lineVal_flip_other hid]

/-- Each component of `Z` is centre-even in the RS-4 sense. -/
theorem zeroModeZ_component_centreEven (n : ℕ) (α : ℝ) (d : Fin 3) :
    CentreEven (fun U : SpatialConfig (spatialTorus3D L) => zeroModeZ n α U d) :=
  fun i c U => by
    show zeroModeZ n α (flipOn (centreSet i c) U) d = zeroModeZ n α U d
    rw [zeroModeZ_centreEven]

lemma continuous_lineVal (n : ℕ) (α : ℝ) (d : Fin 3) (u v : Fin L) :
    Continuous (lineVal (L := L) n α d u v) :=
  continuous_halfRe.comp ((continuous_lineProd d u v).comp
    ((continuous_smearN n α).comp continuous_linkField))

theorem continuous_zeroModeZ (n : ℕ) (α : ℝ) : Continuous (zeroModeZ (L := L) n α) := by
  refine continuous_pi fun d => ?_
  unfold zeroModeZ
  exact continuous_const.mul (continuous_finsetSum _ fun uv _ =>
    (continuous_lineVal n α d uv.1 uv.2).pow 2)

theorem measurable_zeroModeZ (n : ℕ) (α : ℝ) : Measurable (zeroModeZ (L := L) n α) :=
  (continuous_zeroModeZ n α).measurable

end Torus

/-! ## Part 3: flat constant configurations -/

section Flat

open Fin.NatCast

variable {L : ℕ} [NeZero L]

/-- Constant configuration `U_(x,d) = h_d`. -/
def flatConst (h : Fin 3 → SU2Mat) : SpatialConfig (spatialTorus3D L) := fun e => h e.2

lemma dir_p2 (p : (spatialTorus3D L).Plaq) :
    ((spatialTorus3D L).p2 p).2 = ((spatialTorus3D L).p0 p).2 := by
  rcases p with ⟨x, d⟩; fin_cases d <;> rfl

lemma dir_p3 (p : (spatialTorus3D L).Plaq) :
    ((spatialTorus3D L).p3 p).2 = ((spatialTorus3D L).p1 p).2 := by
  rcases p with ⟨x, d⟩; fin_cases d <;> rfl

lemma p0_self (e : (spatialTorus3D L).Edge) : (spatialTorus3D L).p0 e = e := by
  rcases e with ⟨x, d⟩; fin_cases d <;> rfl

lemma nInc_pos (e : (spatialTorus3D L).Edge) : 0 < nInc e := by
  unfold nInc
  have h : 0 < (Finset.univ.filter (fun p => (spatialTorus3D L).p0 p = e)).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p0_self e⟩⟩
  exact_mod_cast (by omega : 0 < _ + _ + _ + _)

section Comm

variable (h : Fin 3 → SU2Mat) (hc : ∀ a b, h a * h b = h b * h a)
include hc

private lemma conj_eq (a b : Fin 3) : h b * h a * (h b)⁻¹ = h a := by
  rw [hc b a, mul_assoc, mul_inv_cancel, mul_one]

private lemma conj_eq' (a b : Fin 3) : (h b)⁻¹ * h a * h b = h a := by
  rw [mul_assoc, ← hc b a, ← mul_assoc, inv_mul_cancel, one_mul]

lemma stapleSum_flatConst (e : (spatialTorus3D L).Edge) :
    stapleSum (linkField (flatConst (L := L) h)) e = nInc e • linkField (flatConst h) e := by
  have k : ∀ (P : (spatialTorus3D L).Plaq → Prop) [DecidablePred P]
      (st : (spatialTorus3D L).Plaq → Mat2), (∀ p, P p → st p = linkField (flatConst h) e) →
      ∑ p ∈ Finset.univ.filter P, st p =
        (Finset.univ.filter P).card • linkField (flatConst h) e := by
    intro P _ st hst
    rw [Finset.sum_congr rfl fun p hp => hst p (Finset.mem_filter.mp hp).2, Finset.sum_const]
  unfold stapleSum
  rw [k _ (staple0 _) fun p hp => ?_, k _ (staple1 _) fun p hp => ?_,
    k _ (staple2 _) fun p hp => ?_, k _ (staple3 _) fun p hp => ?_]
  · unfold nInc
    rw [Nat.cast_smul_eq_nsmul, add_nsmul, add_nsmul, add_nsmul]
  all_goals
    subst hp
    simp only [staple0, staple1, staple2, staple3, linkField, flatConst]
    rw [dir_p2, dir_p3]
  · change (h _ * h _ * (h _)⁻¹).val = _; rw [conj_eq h hc]
  · change ((h _)⁻¹ * h _ * h _).val = _; rw [conj_eq' h hc]
  · change ((h _)⁻¹ * h _ * h _).val = _; rw [conj_eq' h hc]
  · change (h _ * h _ * (h _)⁻¹).val = _; rw [conj_eq h hc]

/-- **Flat commuting constant configurations are fixed by every smearing step.** -/
theorem smearStep_flatConst (α : ℝ) :
    smearStep α (linkField (flatConst (L := L) h)) = linkField (flatConst h) := by
  funext e
  unfold smearStep
  rw [stapleSum_flatConst h hc, smul_smul, div_mul_cancel₀ _ (nInc_pos e).ne', ← add_smul]
  simp

theorem smearN_flatConst (n : ℕ) (α : ℝ) :
    smearN n α (linkField (flatConst (L := L) h)) = linkField (flatConst h) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold smearN at *
    rw [Function.iterate_succ_apply', ih, smearStep_flatConst h hc]

omit hc in
lemma lineProd_flatConst (d : Fin 3) (u v : Fin L) :
    lineProd d u v (linkField (flatConst (L := L) h)) = (h d).val ^ L := by
  unfold lineProd
  have : ((List.range L).map fun k => linkField (flatConst (L := L) h) (lineEdge d k u v)) =
      (List.range L).map fun _ => (h d).val := rfl
  rw [this, List.map_const', List.prod_replicate, List.length_range]

/-- **Value of `Z` on flat commuting constant configurations**: `Z_d = (½ Re Tr h_d^L)²`. -/
theorem zeroModeZ_flatConst (n : ℕ) (α : ℝ) (d : Fin 3) :
    zeroModeZ n α (flatConst (L := L) h) d = (halfRe ((h d).val ^ L)) ^ 2 := by
  unfold zeroModeZ lineVal
  simp only [smearN_flatConst h hc, lineProd_flatConst h, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  push_cast
  field_simp

end Comm

lemma halfRe_one_pow (m : ℕ) : halfRe ((1 : Mat2) ^ m) = 1 := by
  unfold halfRe; simp [Matrix.trace]

/-- `Z = (1,1,1)` on the trivial configuration. -/
theorem zeroModeZ_trivial (n : ℕ) (α : ℝ) (d : Fin 3) :
    zeroModeZ n α (flatConst (L := L) (fun _ => 1)) d = 1 := by
  rw [zeroModeZ_flatConst _ (fun _ _ => rfl)]
  change (halfRe ((1 : Mat2) ^ L)) ^ 2 = 1
  rw [halfRe_one_pow]; norm_num

lemma su2Torus_val_eq (φ : ℝ) :
    (su2Torus φ).val = Matrix.diagonal ![Complex.exp ((φ : ℂ) * Complex.I),
      Complex.exp (-((φ : ℂ) * Complex.I))] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma halfRe_su2Torus_pow (φ : ℝ) (m : ℕ) :
    halfRe ((su2Torus φ).val ^ m) = Real.cos (m * φ) := by
  unfold halfRe
  rw [su2Torus_val_eq, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp only [Fin.sum_univ_two, Pi.pow_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, ← Complex.exp_nat_mul]
  rw [Complex.add_re]
  have h1 : (m : ℂ) * ((φ : ℂ) * Complex.I) = ((m * φ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have h2 : (m : ℂ) * -((φ : ℂ) * Complex.I) = ((-(m * φ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

/-- The quarter abelian toron: `h_0 = su2Torus (π/(2L))`, `h_1 = h_2 = 1`. -/
def quarterToron (L : ℕ) : Fin 3 → SU2Mat := fun d => if d = 0 then su2Torus (Real.pi / (2 * L)) else 1

omit [NeZero L] in
lemma quarterToron_comm (a b : Fin 3) :
    quarterToron L a * quarterToron L b = quarterToron L b * quarterToron L a := by
  unfold quarterToron
  split_ifs <;> simp

/-- `Z_0 = 0` on the quarter abelian toron (a flat configuration with `cos(Lθ) = 0`). -/
theorem zeroModeZ_abelianQuarter (n : ℕ) (α : ℝ) :
    zeroModeZ n α (flatConst (L := L) (quarterToron L)) 0 = 0 := by
  rw [zeroModeZ_flatConst _ quarterToron_comm]
  have : quarterToron L 0 = su2Torus (Real.pi / (2 * L)) := by simp [quarterToron]
  rw [this, halfRe_su2Torus_pow]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have : (L : ℝ) * (Real.pi / (2 * L)) = Real.pi / 2 := by field_simp
  rw [this, Real.cos_pi_div_two]; norm_num

end Flat

/-! ## Part 4: non-degeneracy of `Z` at a fixed lattice -/

section Spread

variable {L : ℕ} [NeZero L]

/-- `Z_0` takes the values `1` and `0` on flat configurations, so it is not constant. -/
theorem zeroModeZ_not_const (n : ℕ) (α : ℝ) :
    zeroModeZ n α (flatConst (L := L) (fun _ => 1)) 0 ≠
      zeroModeZ n α (flatConst (L := L) (quarterToron L)) 0 := by
  rw [zeroModeZ_trivial, zeroModeZ_abelianQuarter]; norm_num

/-- **Strictly positive Haar spread of `Z_0` about every centre `c`.** -/
theorem haar_spread_pos (n : ℕ) (α : ℝ) (c : ℝ) :
    0 < ∫ U, (zeroModeZ (L := L) n α U 0 - c) ^ 2 ∂(sliceHaar (spatialTorus3D L)) := by
  have hcont : Continuous fun U : SpatialConfig (spatialTorus3D L) =>
      (zeroModeZ n α U 0 - c) ^ 2 :=
    (((continuous_apply 0).comp (continuous_zeroModeZ n α)).sub continuous_const).pow 2
  have hne : ∃ U : SpatialConfig (spatialTorus3D L), (zeroModeZ n α U 0 - c) ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hall (flatConst (fun _ => 1))
    have h2 := hall (flatConst (quarterToron L))
    rw [zeroModeZ_trivial] at h1
    rw [zeroModeZ_abelianQuarter] at h2
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linarith
  obtain ⟨U, hU⟩ := hne
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) hU

/-- **Vacuum spread ≥ `m_ψ²` × Haar spread**, for every principal eigenpair and every centre
`c`.  With `c = E_π Z_0` this gives `Var_π(Z_0) ≥ m_ψ(β, L)² · inf_c ∫ (Z_0 − c)² dHaar > 0`:
H_V at one fixed lattice, with a constant that is not uniform in `a`. -/
theorem vacuum_spread_ge_haar_spread {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) (c : ℝ) :
    E.m_ψ ^ 2 * ∫ U, (zeroModeZ (L := L) n α U 0 - c) ^ 2 ∂(sliceHaar (spatialTorus3D L)) ≤
      ∫ U, (E.ψ0 U) ^ 2 * (zeroModeZ n α U 0 - c) ^ 2 ∂(sliceHaar (spatialTorus3D L)) := by
  have hcont : Continuous fun U : SpatialConfig (spatialTorus3D L) =>
      (zeroModeZ n α U 0 - c) ^ 2 :=
    (((continuous_apply 0).comp (continuous_zeroModeZ n α)).sub continuous_const).pow 2
  have hint : Integrable (fun U => (zeroModeZ (L := L) n α U 0 - c) ^ 2)
      (sliceHaar (spatialTorus3D L)) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨Mψ, _, hMψ⟩ := (E.ψ0.pow 2).nonneg_bound
  have hint2 : Integrable (fun U => (E.ψ0 U) ^ 2 * (zeroModeZ (L := L) n α U 0 - c) ^ 2)
      (sliceHaar (spatialTorus3D L)) :=
    hint.bdd_mul (c := Mψ) ((E.ψ0.pow 2).aestronglyMeasurable _)
      (Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hMψ U)
  rw [← integral_const_mul]
  refine integral_mono (hint.const_mul _) hint2 fun U => ?_
  have hm : E.m_ψ ^ 2 ≤ (E.ψ0 U) ^ 2 :=
    pow_le_pow_left₀ E.m_ψ_pos.le (E.ψ0_lower U) 2
  exact mul_le_mul_of_nonneg_right hm (sq_nonneg _)

/-- **Positive vacuum spread at a fixed lattice** (non-uniform H_V). -/
theorem vacuum_spread_pos {β : ℝ} (E : PrincipalEigenpair (spatialTorus3D L) β)
    (n : ℕ) (α : ℝ) (c : ℝ) :
    0 < ∫ U, (E.ψ0 U) ^ 2 * (zeroModeZ (L := L) n α U 0 - c) ^ 2
      ∂(sliceHaar (spatialTorus3D L)) :=
  lt_of_lt_of_le (mul_pos (pow_pos E.m_ψ_pos 2) (haar_spread_pos n α c))
    (vacuum_spread_ge_haar_spread E n α c)

end Spread

/-! ## Part 5: based cross invariants `Y` (relative orientation) and the full coordinate -/

section Cross

open Fin.NatCast

variable {L : ℕ} [NeZero L]

/-- Line product starting at offset `s` along the line (base point `linePt d s u v`). -/
def lineProdOff (d : Fin 3) (s : ℕ) (u v : Fin L) (M : MatField (spatialTorus3D L)) : Mat2 :=
  ((List.range L).map fun k => M (lineEdge d (s + k) u v)).prod

theorem lineProdOff_gauge (g : GaugeGroup (spatialTorus3D L)) (d : Fin 3) (s : ℕ) (u v : Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineProdOff d s u v (gaugeField g M) =
      (g (linePt d (s : Fin L) u v)).val * lineProdOff d s u v M *
        star (g (linePt d (s : Fin L) u v)).val := by
  set G : ℕ → Mat2 := fun k => (g (linePt d ((s + k : ℕ) : Fin L) u v)).val with hGdef
  have hmap : ((List.range L).map fun k => gaugeField g M (lineEdge d (s + k) u v)) =
      (List.range L).map fun k => G k * M (lineEdge d (s + k) u v) * star (G (k + 1)) := by
    refine List.map_congr_left fun k _ => ?_
    unfold gaugeField
    rw [src_lineEdge, dst_lineEdge]
    rfl
  unfold lineProdOff
  rw [hmap, telescope G (fun k => M (lineEdge d (s + k) u v)) (fun k => (g _).unitary_left)
    ((g _).unitary_right) L]
  have hL : ((s + L : ℕ) : Fin L) = (s : Fin L) := by
    rw [Nat.cast_add]; simp
  simp only [hGdef, hL, Nat.add_zero]

theorem lineProdOff_flip_same (d : Fin 3) (s : ℕ) (c u v : Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineProdOff d s u v (flipField (centreSet d c) M) = -lineProdOff d s u v M := by
  unfold lineProdOff
  have hmap : ((List.range L).map fun k =>
        flipField (centreSet d c) M (lineEdge d (s + k) u v)) =
      (List.range L).map fun k => if k = (c - (s : Fin L)).val then -M (lineEdge d (s + k) u v)
        else M (lineEdge d (s + k) u v) := by
    refine List.map_congr_left fun k hk => ?_
    have hkL : k < L := List.mem_range.mp hk
    have hiff : centreSet d c (lineEdge d (s + k) u v) ↔ k = (c - (s : Fin L)).val := by
      unfold centreSet lineEdge
      simp only [coord_linePt, true_and]
      rw [Nat.cast_add]
      constructor
      · intro h
        have h' : (k : Fin L) = c - (s : Fin L) := eq_sub_iff_add_eq'.mpr h
        have := congrArg Fin.val h'
        rwa [Fin.val_natCast, Nat.mod_eq_of_lt hkL] at this
      · intro h
        have h' : (k : Fin L) = c - (s : Fin L) := by
          apply Fin.ext; rw [Fin.val_natCast, Nat.mod_eq_of_lt hkL, h]
        exact eq_sub_iff_add_eq'.mp h'
    unfold flipField
    by_cases h : k = (c - (s : Fin L)).val
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [hmap]
  exact prod_neg_once (fun k => M (lineEdge d (s + k) u v)) _ (List.range L) List.nodup_range
    (List.mem_range.mpr (c - (s : Fin L)).isLt)

theorem lineProdOff_flip_other {i d : Fin 3} (hid : i ≠ d) (s : ℕ) (c u v : Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineProdOff d s u v (flipField (centreSet i c) M) = lineProdOff d s u v M := by
  unfold lineProdOff
  congr 1
  refine List.map_congr_left fun k _ => ?_
  unfold flipField centreSet lineEdge
  rw [if_neg (fun h => hid h.1.symm)]

/-- Transverse coordinates of a site for the line in direction `d`. -/
def transU (d : Fin 3) (x : Fin L × Fin L × Fin L) : Fin L :=
  match d with
  | ⟨0, _⟩ => x.2.1
  | ⟨1, _⟩ => x.1
  | ⟨2, _⟩ => x.1

def transV (d : Fin 3) (x : Fin L × Fin L × Fin L) : Fin L :=
  match d with
  | ⟨0, _⟩ => x.2.2
  | ⟨1, _⟩ => x.2.2
  | ⟨2, _⟩ => x.2.1

omit [NeZero L] in
lemma linePt_base (d : Fin 3) (x : Fin L × Fin L × Fin L) :
    linePt d (coord x d) (transU d x) (transV d x) = x := by
  fin_cases d <;> rfl

/-- The closed line in direction `d` through `x`, based at `x`. -/
def lineAt (d : Fin 3) (x : Fin L × Fin L × Fin L) (M : MatField (spatialTorus3D L)) : Mat2 :=
  lineProdOff d (coord x d).val (transU d x) (transV d x) M

theorem lineAt_gauge (g : GaugeGroup (spatialTorus3D L)) (d : Fin 3) (x : Fin L × Fin L × Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineAt d x (gaugeField g M) = (g x).val * lineAt d x M * star (g x).val := by
  unfold lineAt
  rw [lineProdOff_gauge]
  have : (((coord x d).val : ℕ) : Fin L) = coord x d := Fin.cast_val_eq_self _
  rw [this, linePt_base]

theorem lineAt_flip_same (d : Fin 3) (c : Fin L) (x : Fin L × Fin L × Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineAt d x (flipField (centreSet d c) M) = -lineAt d x M :=
  lineProdOff_flip_same _ _ _ _ _ _

theorem lineAt_flip_other {i d : Fin 3} (hid : i ≠ d) (c : Fin L) (x : Fin L × Fin L × Fin L)
    (M : MatField (spatialTorus3D L)) :
    lineAt d x (flipField (centreSet i c) M) = lineAt d x M :=
  lineProdOff_flip_other hid _ _ _ _ _

lemma halfRe_conj_mul (g : SU2Mat) (A B : Mat2) :
    halfRe ((g.val * A * star g.val) * (g.val * B * star g.val)) = halfRe (A * B) := by
  have : (g.val * A * star g.val) * (g.val * B * star g.val) = g.val * (A * B) * star g.val := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star g.val) g.val, g.unitary_left, Matrix.one_mul]
  rw [this, halfRe_conj]

/-- Based cross invariant at `x`: `½ReTr P_d · ½ReTr P_e · ½ReTr(P_d P_e)`. -/
def crossVal (n : ℕ) (α : ℝ) (d e : Fin 3) (x : Fin L × Fin L × Fin L)
    (U : SpatialConfig (spatialTorus3D L)) : ℝ :=
  halfRe (lineAt d x (smearN n α (linkField U))) * halfRe (lineAt e x (smearN n α (linkField U))) *
    halfRe (lineAt d x (smearN n α (linkField U)) * lineAt e x (smearN n α (linkField U)))

/-- **Box-averaged cross invariants** `Y_j = L⁻³ Σ_x crossVal (j+1) (j+2) x`, `j : Fin 3`
(the pair of directions other than `j`). -/
def zeroModeY (n : ℕ) (α : ℝ) (U : SpatialConfig (spatialTorus3D L)) : Fin 3 → ℝ :=
  fun j => (1 / (L : ℝ) ^ 3) * ∑ x : Fin L × Fin L × Fin L, crossVal n α (j + 1) (j + 2) x U

theorem crossVal_gaugeInvariant (n : ℕ) (α : ℝ) (d e : Fin 3) (x : Fin L × Fin L × Fin L)
    (g : GaugeGroup (spatialTorus3D L)) (U : SpatialConfig (spatialTorus3D L)) :
    crossVal n α d e x (gaugeAct (spatialTorus3D L) g U) = crossVal n α d e x U := by
  unfold crossVal
  rw [linkField_gaugeAct, smearN_gauge, lineAt_gauge, lineAt_gauge, halfRe_conj, halfRe_conj,
    halfRe_conj_mul]

theorem zeroModeY_gaugeInvariant (n : ℕ) (α : ℝ) (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) :
    zeroModeY n α (gaugeAct (spatialTorus3D L) g U) = zeroModeY n α U := by
  funext j
  unfold zeroModeY
  simp only [crossVal_gaugeInvariant]

theorem crossVal_centreEven (n : ℕ) (α : ℝ) {d e : Fin 3} (hde : d ≠ e) (i : Fin 3) (c : Fin L)
    (x : Fin L × Fin L × Fin L) (U : SpatialConfig (spatialTorus3D L)) :
    crossVal n α d e x (flipOn (centreSet i c) U) = crossVal n α d e x U := by
  unfold crossVal
  rw [linkField_flipOn, smearN_flip _ (centreSet_plaqEven i c)]
  by_cases hid : i = d
  · subst hid
    rw [lineAt_flip_same, lineAt_flip_other hde, Matrix.neg_mul, halfRe_neg, halfRe_neg]; ring
  · by_cases hie : i = e
    · subst hie
      rw [lineAt_flip_same, lineAt_flip_other hid, Matrix.mul_neg, halfRe_neg, halfRe_neg]; ring
    · rw [lineAt_flip_other hid, lineAt_flip_other hie]

lemma succ_ne_succ_succ (j : Fin 3) : j + 1 ≠ j + 2 := by
  fin_cases j <;> decide

/-- **`Y` is centre-even.** -/
theorem zeroModeY_centreEven (n : ℕ) (α : ℝ) (i : Fin 3) (c : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    zeroModeY n α (flipOn (centreSet i c) U) = zeroModeY n α U := by
  funext j
  unfold zeroModeY
  simp only [crossVal_centreEven n α (succ_ne_succ_succ j)]

lemma continuous_lineAt (d : Fin 3) (x : Fin L × Fin L × Fin L) :
    Continuous (lineAt (L := L) d x) := by
  unfold lineAt lineProdOff
  exact continuous_list_prod _ fun k _ => continuous_apply _

lemma continuous_crossVal (n : ℕ) (α : ℝ) (d e : Fin 3) (x : Fin L × Fin L × Fin L) :
    Continuous (crossVal (L := L) n α d e x) := by
  have hs : Continuous fun U : SpatialConfig (spatialTorus3D L) => smearN n α (linkField U) :=
    (continuous_smearN n α).comp continuous_linkField
  have hd := (continuous_lineAt d x).comp hs
  have he := (continuous_lineAt e x).comp hs
  unfold crossVal
  exact ((continuous_halfRe.comp hd).mul (continuous_halfRe.comp he)).mul
    (continuous_halfRe.comp (hd.mul he))

theorem continuous_zeroModeY (n : ℕ) (α : ℝ) : Continuous (zeroModeY (L := L) n α) := by
  refine continuous_pi fun j => ?_
  unfold zeroModeY
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_crossVal n α _ _ x)

/-- **The full zero-mode coordinate** `(Z, Y) : SpatialConfig → (Fin 3 → ℝ) × (Fin 3 → ℝ)`. -/
def zeroModeFull (n : ℕ) (α : ℝ) (U : SpatialConfig (spatialTorus3D L)) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (zeroModeZ n α U, zeroModeY n α U)

theorem continuous_zeroModeFull (n : ℕ) (α : ℝ) : Continuous (zeroModeFull (L := L) n α) :=
  (continuous_zeroModeZ n α).prodMk (continuous_zeroModeY n α)

theorem measurable_zeroModeFull (n : ℕ) (α : ℝ) : Measurable (zeroModeFull (L := L) n α) :=
  (continuous_zeroModeFull n α).measurable

theorem zeroModeFull_gaugeInvariant (n : ℕ) (α : ℝ) (g : GaugeGroup (spatialTorus3D L))
    (U : SpatialConfig (spatialTorus3D L)) :
    zeroModeFull n α (gaugeAct (spatialTorus3D L) g U) = zeroModeFull n α U := by
  unfold zeroModeFull; rw [zeroModeZ_gaugeInvariant, zeroModeY_gaugeInvariant]

theorem zeroModeFull_centreEven (n : ℕ) (α : ℝ) (i : Fin 3) (c : Fin L)
    (U : SpatialConfig (spatialTorus3D L)) :
    zeroModeFull n α (flipOn (centreSet i c) U) = zeroModeFull n α U := by
  unfold zeroModeFull; rw [zeroModeZ_centreEven, zeroModeY_centreEven]

/-! ### Values on abelian torons and separation of the relative orientation -/

lemma su2Torus_comm (a b : ℝ) : su2Torus a * su2Torus b = su2Torus b * su2Torus a := by
  apply SU2Mat.ext
  change (su2Torus a).val * (su2Torus b).val = (su2Torus b).val * (su2Torus a).val
  rw [su2Torus_val_eq, su2Torus_val_eq, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

lemma halfRe_su2Torus_pow_mul (a b : ℝ) (m : ℕ) :
    halfRe ((su2Torus a).val ^ m * (su2Torus b).val ^ m) = Real.cos (m * a + m * b) := by
  have : (su2Torus a).val ^ m * (su2Torus b).val ^ m = (su2Torus (a + b)).val ^ m := by
    have hcomm : Commute (su2Torus a).val (su2Torus b).val :=
      congrArg SU2Mat.val (su2Torus_comm a b)
    rw [← hcomm.mul_pow]
    congr 1
    change ((su2Torus a) * (su2Torus b)).val = _
    congr 1
    apply SU2Mat.ext
    change (su2Torus a).val * (su2Torus b).val = (su2Torus (a + b)).val
    rw [su2Torus_val_eq, su2Torus_val_eq, su2Torus_val_eq, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp [← Complex.exp_add] <;> ring_nf
  rw [this, halfRe_su2Torus_pow]; ring_nf

/-- Abelian toron with holonomy angles `φ_d`: `U_(x,d) = su2Torus (φ_d / L)`. -/
def abelianToron (L : ℕ) (φ : Fin 3 → ℝ) : Fin 3 → SU2Mat := fun d => su2Torus (φ d / L)

omit [NeZero L] in
lemma abelianToron_comm (φ : Fin 3 → ℝ) (a b : Fin 3) :
    abelianToron L φ a * abelianToron L φ b = abelianToron L φ b * abelianToron L φ a :=
  su2Torus_comm _ _

lemma lineAt_flatConst (h : Fin 3 → SU2Mat) (d : Fin 3) (x : Fin L × Fin L × Fin L) :
    lineAt d x (linkField (flatConst (L := L) h)) = (h d).val ^ L := by
  unfold lineAt lineProdOff
  have : ((List.range L).map fun k => linkField (flatConst (L := L) h)
      (lineEdge d ((coord x d).val + k) (transU d x) (transV d x))) =
      (List.range L).map fun _ => (h d).val := rfl
  rw [this, List.map_const', List.prod_replicate, List.length_range]

/-- **`Z` on abelian torons**: `Z_d = cos² φ_d`. -/
theorem zeroModeZ_abelianToron (n : ℕ) (α : ℝ) (φ : Fin 3 → ℝ) (d : Fin 3) :
    zeroModeZ n α (flatConst (L := L) (abelianToron L φ)) d = Real.cos (φ d) ^ 2 := by
  rw [zeroModeZ_flatConst _ (abelianToron_comm φ)]
  unfold abelianToron
  rw [halfRe_su2Torus_pow]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [show (L : ℝ) * (φ d / L) = φ d by field_simp]

/-- **`Y` on abelian torons**: `Y_j = cos φ_d cos φ_e cos(φ_d + φ_e)`, `(d, e) = (j+1, j+2)`. -/
theorem zeroModeY_abelianToron (n : ℕ) (α : ℝ) (φ : Fin 3 → ℝ) (j : Fin 3) :
    zeroModeY n α (flatConst (L := L) (abelianToron L φ)) j =
      Real.cos (φ (j + 1)) * Real.cos (φ (j + 2)) * Real.cos (φ (j + 1) + φ (j + 2)) := by
  unfold zeroModeY crossVal
  simp only [smearN_flatConst _ (abelianToron_comm φ), lineAt_flatConst, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  unfold abelianToron
  rw [halfRe_su2Torus_pow, halfRe_su2Torus_pow, halfRe_su2Torus_pow_mul]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [show (L : ℝ) * (φ (j + 1) / L) = φ (j + 1) by field_simp,
    show (L : ℝ) * (φ (j + 2) / L) = φ (j + 2) by field_simp]
  push_cast
  field_simp

/-- The two abelian torons with angles `(π/4, ±π/4, 0)`. -/
def orientPlus : Fin 3 → ℝ := ![Real.pi / 4, Real.pi / 4, 0]
def orientMinus : Fin 3 → ℝ := ![Real.pi / 4, -(Real.pi / 4), 0]

/-- **`Z` alone does not separate the relative orientation; `Y` does.**  The abelian torons
with angles `(π/4, π/4, 0)` and `(π/4, −π/4, 0)` have the same `Z` but different `Y_2`
(`0` versus `1/2`).  (MIDDLE-H's observable `sin 2θ₁ sin 2θ₂` equals `+1` and `−1` on them.) -/
theorem orientation_separated (n : ℕ) (α : ℝ) :
    zeroModeZ n α (flatConst (L := L) (abelianToron L orientPlus)) =
      zeroModeZ n α (flatConst (L := L) (abelianToron L orientMinus)) ∧
    zeroModeY n α (flatConst (L := L) (abelianToron L orientPlus)) 2 = 0 ∧
    zeroModeY n α (flatConst (L := L) (abelianToron L orientMinus)) 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · funext d
    rw [zeroModeZ_abelianToron, zeroModeZ_abelianToron]
    fin_cases d <;> simp [orientPlus, orientMinus, Real.cos_neg]
  · rw [zeroModeY_abelianToron]
    have h1 : ((2 : Fin 3) + 1) = 0 := by decide
    have h2 : ((2 : Fin 3) + 2) = 1 := by decide
    rw [h1, h2]
    simp only [orientPlus, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]; ring
  · rw [zeroModeY_abelianToron]
    have h1 : ((2 : Fin 3) + 1) = 0 := by decide
    have h2 : ((2 : Fin 3) + 2) = 1 := by decide
    rw [h1, h2]
    simp only [orientMinus, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [add_neg_cancel, Real.cos_zero, Real.cos_neg, Real.cos_pi_div_four, mul_one,
      ← sq, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num

end Cross

end

/-! ## Axiom audit -/

#print axioms smearN_gauge
#print axioms smearN_flip
#print axioms continuous_smearN
#print axioms lineProd_gauge
#print axioms lineProd_flip_same
#print axioms lineProd_flip_other
#print axioms zeroModeZ_gaugeInvariant
#print axioms zeroModeZ_centreEven
#print axioms zeroModeZ_component_centreEven
#print axioms continuous_zeroModeZ
#print axioms measurable_zeroModeZ
#print axioms smearN_flatConst
#print axioms zeroModeZ_flatConst
#print axioms zeroModeZ_trivial
#print axioms zeroModeZ_abelianQuarter
#print axioms zeroModeZ_not_const
#print axioms haar_spread_pos
#print axioms vacuum_spread_ge_haar_spread
#print axioms vacuum_spread_pos
#print axioms lineAt_gauge
#print axioms lineAt_flip_same
#print axioms zeroModeY_gaugeInvariant
#print axioms zeroModeY_centreEven
#print axioms continuous_zeroModeFull
#print axioms measurable_zeroModeFull
#print axioms zeroModeFull_gaugeInvariant
#print axioms zeroModeFull_centreEven
#print axioms zeroModeZ_abelianToron
#print axioms zeroModeY_abelianToron
#print axioms orientation_separated

end MathIR.YM.R2ZeroModeCoordinate
