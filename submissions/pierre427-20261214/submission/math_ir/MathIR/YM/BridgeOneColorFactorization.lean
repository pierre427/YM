/-
  MathIR/YM/BridgeOneColorFactorization.lean
  -------------------------------------------
  BRIDGE-1 (YM bridge round, 2026-12-01).  Exact conditional geometry of the parallel
  colour update on the actual temporal-gauge Wilson transfer weights
  (`leanprover/lean4:v4.32.0`, Mathlib).

  Objects (all from `MathIR/YM/CanonicalTransferOperatorVacuum.lean`):
  `SpatialSlice`, `spatialTorus3D L`, `SpatialConfig S = S.Edge → SU2Mat`,
  `plaqHolonomy`, `spatialWilsonAction S U = ∑_p halfReTr (U_p)`,
  `interSliceKinetic S U U' = ∑_e halfReTr (U_e (U'_e)⁻¹)` and
  `wilsonTransferKernel S β U U' = exp((β/2)S(U)) · exp(β·kin(U,U')) · exp((β/2)S(U'))`.

  For a central slice `U` between frozen neighbours `U₋`, `U₊`, the product of the two
  adjacent transfer kernels is `K(U₋,U) K(U,U₊) = exp(β Φ(U)) · (factor free of U)` with
    `Φ(U) = spatialWilsonAction S U + interSliceKinetic S U₋ U + interSliceKinetic S U U₊`
  (`kernel_pair_eq`).

  Main results.
  * `centralLogWeight_split` (any slice, any colouring that is injective on the four edges
    of every plaquette, any finite set `C` of links of one colour `k`, any replacement `V`):
      `Φ(U with C replaced by V) = Φ(U) + ∑_{e ∈ C} (Φ(U with e replaced by V e) − Φ(U))`.
    So the UNNORMALISED three-slice Wilson weight, as a function of the links of one colour
    class with all other links of the central slice and both neighbouring slices frozen, is a
    product of one-link factors (`kernel_pair_split` is the multiplicative form on
    `wilsonTransferKernel` itself).  That the conditional LAW is then a product of one-link
    Wilson tilts is the standard Fubini/normalisation step, written, not formalized here.
  * `torusColor` : the explicit four-colouring of positive links of `spatialTorus3D L`
    (palette `ZMod 2 × ZMod 2`, Codex's formula), and `torusColor_injective_on_plaq`:
    for every even `L`, the four edges of every spatial plaquette carry four distinct colours.
    This is the statement for the actual repository torus and every even side, not a
    finite stencil check.
  * `torus_centralLogWeight_split` : the instance on `spatialTorus3D L`, `L` even.
  * `torusColor_shift_own_direction` : every straight winding line is monochromatic (any `L`),
    so the colour form of a single winding-loop trace involves one class only; this gives the
    elementary single-line upper bound `κ_R ≤ 1/q` written (not formalized) in
    `BRIDGE1_REPORT.md`.
  * `four_colours_needed` : any colouring with distinct colours on plaquette edges uses at
    least four colours, so four is optimal.  The theorem has no side hypothesis on `L`; it has
    content only when a plaquette-proper colouring exists (e.g. `torusColor` for even `L`).
    For degenerate sides such as `L = 1`, where the four edge slots of a plaquette need not be
    distinct links, the hypothesis may be unsatisfiable and the statement vacuous.

  classification: derived_lemma; Category A infrastructure on the actual Wilson weights.  This
  is the exact algebraic factorization on which the three-slice colour operator `R` of
  `proofs/reports/ym-wilson-vacuum-parallel-coercivity.md` rests.  Classical.
  scope: "exploratory_research".  verification_level: 2 (audited: false,
  bridge_status: "unassessed").

  what_it_does_not_establish:
  - No measure-theoretic conditional-law statement is formalized: the result is the exact
    factorization of the density, from which the product form of the conditional law follows
    by Fubini; that last step is not written in Lean here.
  - No coercivity or spectral estimate for `R` or for the transfer operator, at any coupling.
  - Odd spatial sides are not covered by `torusColor` (the parity colouring fails at the seam).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathIR.YM.CanonicalTransferOperatorVacuum

set_option maxHeartbeats 400000
set_option autoImplicit false

namespace MathIR.YM.BridgeOneColorFactorization

open MathIR.YM.CanonicalTransferOperatorVacuum
open MathIR.YM.SU2HaarWeylPushforward
open MathIR.Bridge.CompactGroupOSInstantiation

noncomputable section

/-- Replace the links in `C` of `U` by those of `V`. -/
def mixOn {S : SpatialSlice} (C : Finset S.Edge) (U V : SpatialConfig S) : SpatialConfig S :=
  fun e => if e ∈ C then V e else U e

/-- The `U`-dependent exponent of `K(U₋,U) K(U,U₊)` (central slice `U`). -/
def centralLogWeight (S : SpatialSlice) (Um Up U : SpatialConfig S) : ℝ :=
  spatialWilsonAction S U + interSliceKinetic S Um U + interSliceKinetic S U Up

/-- The four edges of a plaquette. -/
def plaqEdge (S : SpatialSlice) (p : S.Plaq) : Fin 4 → S.Edge
  | 0 => S.p0 p
  | 1 => S.p1 p
  | 2 => S.p2 p
  | 3 => S.p3 p

/-- A colouring is plaquette-proper if the four edges of every plaquette have distinct colours. -/
def PlaqProper {S : SpatialSlice} {κ : Type*} (col : S.Edge → κ) : Prop :=
  ∀ p : S.Plaq, Function.Injective (fun i : Fin 4 => col (plaqEdge S p i))

lemma plaqHolonomy_congr {S : SpatialSlice} (U U' : SpatialConfig S) (p : S.Plaq)
    (h : ∀ i : Fin 4, U (plaqEdge S p i) = U' (plaqEdge S p i)) :
    plaqHolonomy S U p = plaqHolonomy S U' p := by
  unfold plaqHolonomy
  rw [show U (S.p0 p) = U' (S.p0 p) from h 0, show U (S.p1 p) = U' (S.p1 p) from h 1,
    show U (S.p2 p) = U' (S.p2 p) from h 2, show U (S.p3 p) = U' (S.p3 p) from h 3]

section Split

variable {S : SpatialSlice} {κ : Type*} (col : S.Edge → κ)

/-- In a plaquette-proper colouring, two distinct links of one colour never lie on the same
plaquette. -/
lemma not_both_on_plaq (hcol : PlaqProper col) {k : κ} {p : S.Plaq} {e e' : S.Edge}
    (he : col e = k) (he' : col e' = k) (hpe : ∃ i, plaqEdge S p i = e)
    (hpe' : ∃ i, plaqEdge S p i = e') : e = e' := by
  obtain ⟨i, rfl⟩ := hpe
  obtain ⟨j, rfl⟩ := hpe'
  have : i = j := hcol p (by simp only; rw [he, he'])
  rw [this]

/-- Plaquette term of the split: for a set `C` of colour-`k` links, the change of one
plaquette under replacing `C` is the sum of the single-link changes. -/
lemma plaq_split (hcol : PlaqProper col) (k : κ) (C : Finset S.Edge)
    (hC : ∀ e ∈ C, col e = k) (U V : SpatialConfig S) (p : S.Plaq) :
    halfReTr (plaqHolonomy S (mixOn C U V) p) - halfReTr (plaqHolonomy S U p) =
      ∑ e ∈ C, (halfReTr (plaqHolonomy S (mixOn {e} U V) p) - halfReTr (plaqHolonomy S U p)) := by
  by_cases hp : ∃ e ∈ C, ∃ i, plaqEdge S p i = e
  · obtain ⟨e₀, he₀C, he₀p⟩ := hp
    rw [Finset.sum_eq_single e₀]
    · congr 2
      apply plaqHolonomy_congr
      intro i
      simp only [mixOn, Finset.mem_singleton]
      by_cases hi : plaqEdge S p i ∈ C
      · have : plaqEdge S p i = e₀ :=
          not_both_on_plaq col hcol (hC _ hi) (hC _ he₀C) ⟨i, rfl⟩ he₀p
        rw [this]; simp [he₀C]
      · have hne : plaqEdge S p i ≠ e₀ := fun h => hi (h ▸ he₀C)
        simp [hi, hne]
    · intro e heC hne
      have : plaqHolonomy S (mixOn {e} U V) p = plaqHolonomy S U p := by
        apply plaqHolonomy_congr
        intro i
        simp only [mixOn, Finset.mem_singleton]
        by_cases hi : plaqEdge S p i = e
        · exact absurd (not_both_on_plaq col hcol (hC _ heC) (hC _ he₀C) ⟨i, hi⟩ he₀p) hne
        · simp [hi]
      rw [this, sub_self]
    · intro h; exact absurd he₀C h
  · push Not at hp
    have h1 : plaqHolonomy S (mixOn C U V) p = plaqHolonomy S U p := by
      apply plaqHolonomy_congr
      intro i
      simp only [mixOn]
      by_cases hi : plaqEdge S p i ∈ C
      · exact absurd rfl (hp _ hi i)
      · simp [hi]
    rw [h1, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro e heC
    have : plaqHolonomy S (mixOn {e} U V) p = plaqHolonomy S U p := by
      apply plaqHolonomy_congr
      intro i
      simp only [mixOn, Finset.mem_singleton]
      by_cases hi : plaqEdge S p i = e
      · exact absurd hi (hp e heC i)
      · simp [hi]
    rw [this, sub_self]

/-- Spatial action split over a colour class. -/
lemma spatialWilsonAction_split (hcol : PlaqProper col) (k : κ) (C : Finset S.Edge)
    (hC : ∀ e ∈ C, col e = k) (U V : SpatialConfig S) :
    spatialWilsonAction S (mixOn C U V) - spatialWilsonAction S U =
      ∑ e ∈ C, (spatialWilsonAction S (mixOn {e} U V) - spatialWilsonAction S U) := by
  unfold spatialWilsonAction
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ => plaq_split col hcol k C hC U V p)

/-- A single-link sum `∑_e φ e (U e)` splits over any finite set of links. -/
lemma linkSum_split (φ : S.Edge → SU2Mat → ℝ) (C : Finset S.Edge) (U V : SpatialConfig S) :
    (∑ e, φ e (mixOn C U V e)) - ∑ e, φ e (U e) =
      ∑ c ∈ C, ((∑ e, φ e (mixOn {c} U V e)) - ∑ e, φ e (U e)) := by
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [mixOn, Finset.mem_singleton]
  by_cases he : e ∈ C
  · rw [Finset.sum_eq_single e]
    · simp [he]
    · intro c _ hce; simp [Ne.symm hce]
    · intro h; exact absurd he h
  · simp only [he, if_false, sub_self]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    have : e ≠ c := fun h => he (h ▸ hc)
    simp [this]

/-- **Colour-class split of the three-slice Wilson exponent.**  Replacing a finite set `C`
of colour-`k` links changes `Φ` by the sum of the single-link changes. -/
theorem centralLogWeight_split (hcol : PlaqProper col) (k : κ) (C : Finset S.Edge)
    (hC : ∀ e ∈ C, col e = k) (Um Up U V : SpatialConfig S) :
    centralLogWeight S Um Up (mixOn C U V) =
      centralLogWeight S Um Up U +
        ∑ e ∈ C, (centralLogWeight S Um Up (mixOn {e} U V) - centralLogWeight S Um Up U) := by
  have hs := spatialWilsonAction_split col hcol k C hC U V
  have h1 := linkSum_split (fun e x => halfReTr (Um e * x⁻¹)) C U V
  have h2 := linkSum_split (fun e x => halfReTr (x * (Up e)⁻¹)) C U V
  unfold centralLogWeight interSliceKinetic
  have hsum : ∀ e ∈ C,
      (spatialWilsonAction S (mixOn {e} U V) + ∑ x, halfReTr (Um x * (mixOn {e} U V x)⁻¹) +
          ∑ x, halfReTr (mixOn {e} U V x * (Up x)⁻¹)) -
        (spatialWilsonAction S U + ∑ x, halfReTr (Um x * (U x)⁻¹) +
          ∑ x, halfReTr (U x * (Up x)⁻¹)) =
      (spatialWilsonAction S (mixOn {e} U V) - spatialWilsonAction S U) +
        ((∑ x, halfReTr (Um x * (mixOn {e} U V x)⁻¹)) - ∑ x, halfReTr (Um x * (U x)⁻¹)) +
        ((∑ x, halfReTr (mixOn {e} U V x * (Up x)⁻¹)) - ∑ x, halfReTr (U x * (Up x)⁻¹)) := by
    intro e _; ring
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← hs, ← h1,
    ← h2]
  ring

/-- The pair of adjacent transfer kernels is `exp(β Φ(U))` times a factor free of `U`. -/
theorem kernel_pair_eq (β : ℝ) (Um Up U : SpatialConfig S) :
    wilsonTransferKernel S β Um U * wilsonTransferKernel S β U Up =
      Real.exp ((β / 2) * spatialWilsonAction S Um + (β / 2) * spatialWilsonAction S Up) *
        Real.exp (β * centralLogWeight S Um Up U) := by
  unfold wilsonTransferKernel centralLogWeight
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-- **Multiplicative form on the actual kernels.**  With the neighbours frozen, the weight
`K(U₋,U)K(U,U₊)` of the central slice, as a function of the colour-`k` links in `C`, factors
as `K(U₋,U)K(U,U₊)` times a product of one-link ratios. -/
theorem kernel_pair_split (hcol : PlaqProper col) (k : κ) (C : Finset S.Edge)
    (hC : ∀ e ∈ C, col e = k) (β : ℝ) (Um Up U V : SpatialConfig S) :
    wilsonTransferKernel S β Um (mixOn C U V) * wilsonTransferKernel S β (mixOn C U V) Up =
      (wilsonTransferKernel S β Um U * wilsonTransferKernel S β U Up) *
        ∏ e ∈ C, Real.exp (β * (centralLogWeight S Um Up (mixOn {e} U V) -
          centralLogWeight S Um Up U)) := by
  rw [kernel_pair_eq, kernel_pair_eq, centralLogWeight_split col hcol k C hC Um Up U V,
    ← Real.exp_sum, mul_add, Finset.mul_sum]
  simp only [Real.exp_add]
  ring

end Split

/-! ### The explicit four-colouring of `spatialTorus3D L`, `L` even -/

section Torus

variable {L : ℕ} [NeZero L]

/-- Parity of a torus coordinate. -/
def par (x : Fin L) : ZMod 2 := (x.val : ZMod 2)

lemma par_add_one (hL : Even L) (x : Fin L) : par (x + 1) = par x + 1 := by
  unfold par
  have hL2 : 2 ≤ L := by
    obtain ⟨r, hr⟩ := hL
    have : L ≠ 0 := NeZero.ne L
    omega
  have h1 : (1 : Fin L).val = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  have hdvd : 2 ∣ L := even_iff_two_dvd.mp hL
  rw [← ZMod.natCast_mod ((x.val + 1) % L) 2, Nat.mod_mod_of_dvd _ hdvd, ZMod.natCast_mod]
  push_cast
  ring

/-- Codex's four-colouring with palette `ZMod 2 × ZMod 2` (`u = (1,0)`, `v = (0,1)`):
`c₀ = u x₁ + v x₂`, `c₁ = v + u x₀ + (u+v) x₂`, `c₂ = u + v + v x₀ + (u+v) x₁`. -/
def torusColor (e : (spatialTorus3D L).Edge) : ZMod 2 × ZMod 2 :=
  match e.2 with
  | ⟨0, _⟩ => (par e.1.2.1, par e.1.2.2)
  | ⟨1, _⟩ => (par e.1.1 + par e.1.2.2, 1 + par e.1.2.2)
  | ⟨2, _⟩ => (1 + par e.1.2.1, 1 + par e.1.1 + par e.1.2.1)

/-- Pure `ZMod 2` core: the colour quadruples of the three plaquette orientations are
injective for all parities. -/
lemma colour_quadruples_injective :
    ∀ a b c : ZMod 2,
      Function.Injective (![(b, c), (a + 1 + c, 1 + c), (b + 1, c), (a + c, 1 + c)] :
        Fin 4 → ZMod 2 × ZMod 2) ∧
      Function.Injective (![(a + c, 1 + c), (1 + (b + 1), 1 + a + (b + 1)),
        (a + (c + 1), 1 + (c + 1)), (1 + b, 1 + a + b)] : Fin 4 → ZMod 2 × ZMod 2) ∧
      Function.Injective (![(1 + b, 1 + a + b), (b, c + 1), (1 + b, 1 + (a + 1) + b), (b, c)] :
        Fin 4 → ZMod 2 × ZMod 2) := by
  decide

/-- **Four distinct colours on every spatial plaquette of `spatialTorus3D L`, `L` even.** -/
theorem torusColor_injective_on_plaq (hL : Even L) :
    PlaqProper (S := spatialTorus3D L) torusColor := by
  intro p
  rcases p with ⟨⟨x, y, z⟩, d⟩
  obtain ⟨h0, h1, h2⟩ := colour_quadruples_injective (par x) (par y) (par z)
  fin_cases d
  · convert h0 using 1
    funext i
    fin_cases i <;>
      simp [plaqEdge, torusColor, spatialTorus3D, par_add_one hL]
  · convert h1 using 1
    funext i
    fin_cases i <;>
      simp [plaqEdge, torusColor, spatialTorus3D, par_add_one hL]
  · convert h2 using 1
    funext i
    fin_cases i <;>
      simp [plaqEdge, torusColor, spatialTorus3D, par_add_one hL]

/-- **Monochromatic winding lines.**  Shifting a link along its own direction does not change
its colour (any side `L`).  Hence every straight winding line of `spatialTorus3D L` lies in one
colour class, so a winding-loop trace is a function of the links of a single class. -/
theorem torusColor_shift_own_direction (x y z : Fin L) :
    torusColor (((x + 1, y, z), 0) : (spatialTorus3D L).Edge) = torusColor (((x, y, z), 0) : (spatialTorus3D L).Edge) ∧
    torusColor (((x, y + 1, z), 1) : (spatialTorus3D L).Edge) = torusColor (((x, y, z), 1) : (spatialTorus3D L).Edge) ∧
    torusColor (((x, y, z + 1), 2) : (spatialTorus3D L).Edge) = torusColor (((x, y, z), 2) : (spatialTorus3D L).Edge) :=
  ⟨rfl, rfl, rfl⟩

/-- The colour-class split on the actual torus, every even side. -/
theorem torus_centralLogWeight_split (hL : Even L) (k : ZMod 2 × ZMod 2)
    (C : Finset (spatialTorus3D L).Edge) (hC : ∀ e ∈ C, torusColor e = k)
    (Um Up U V : SpatialConfig (spatialTorus3D L)) :
    centralLogWeight _ Um Up (mixOn C U V) =
      centralLogWeight _ Um Up U +
        ∑ e ∈ C, (centralLogWeight _ Um Up (mixOn {e} U V) - centralLogWeight _ Um Up U) :=
  centralLogWeight_split torusColor (torusColor_injective_on_plaq hL) k C hC Um Up U V

/-- Four colours are necessary: a plaquette-proper colouring of `spatialTorus3D L` into a
finite palette has at least four colours. -/
theorem four_colours_needed {κ : Type*} [Fintype κ] (col : (spatialTorus3D L).Edge → κ)
    (hcol : PlaqProper col) : 4 ≤ Fintype.card κ := by
  have h := Fintype.card_le_of_injective _ (hcol (((0 : Fin L), (0 : Fin L), (0 : Fin L)), 0))
  simpa using h

end Torus

end

end MathIR.YM.BridgeOneColorFactorization

#print axioms MathIR.YM.BridgeOneColorFactorization.centralLogWeight_split
#print axioms MathIR.YM.BridgeOneColorFactorization.kernel_pair_eq
#print axioms MathIR.YM.BridgeOneColorFactorization.kernel_pair_split
#print axioms MathIR.YM.BridgeOneColorFactorization.torusColor_injective_on_plaq
#print axioms MathIR.YM.BridgeOneColorFactorization.torusColor_shift_own_direction
#print axioms MathIR.YM.BridgeOneColorFactorization.torus_centralLogWeight_split
#print axioms MathIR.YM.BridgeOneColorFactorization.four_colours_needed
