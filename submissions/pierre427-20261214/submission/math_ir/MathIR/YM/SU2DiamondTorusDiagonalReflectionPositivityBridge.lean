import MathIR.YM.SU24DTorusReflectionPositivityAndLargeField

/-!
# Exact Positive Diagonal Hyperplane Reflection Positivity ($\Theta_{03}$, $x_0 = x_3$) on the 4D `SU(2)` Diamond Torus (Untwisted & $k_{12} = 1$ Twisted)

Complements the standard-torus obstruction (`SU2WilsonDiagonalReflectionObstruction`, where
$\theta_{03}$ shifts the opposite diagonal $H_N$ by $(N, N)$ and violates reflection positivity
for gauge-invariant observables on $(\mathbb{Z}/2N\mathbb{Z})^4$) by establishing exact,
unconditional diagonal hyperplane reflection positivity on the 45°-rotated 4D diamond torus
$\Gamma_{\mathrm{diag}}(M, N, L_1, L_2)$:

1. **4D Diamond Torus Geometry & $\Theta_{03}$ Reflection (`DiamondSite`, `diagReflSite`,
   `diagReflLink`, `diagReflPlaq`):**
   - Light-cone coordinates $(u, v) \in \mathbb{Z}/2M\mathbb{Z} \times \mathbb{Z}/2N\mathbb{Z}$
     with $u \equiv v \pmod 2$ in the $(0, 3)$ plane, and arbitrary periodic transverse sizes
     $L_1, L_2 \ge 1$ in the $(1, 2)$ plane.
   - $\Theta_{03}(u, v, x_1, x_2) = (u, -v, x_1, x_2)$ fixes **both** hyperplanes
     $H_0 = \{v = 0\}$ and $H_N = \{v = N\}$ pointwise, with **zero cut links**.
2. **Exact 3-Way Link Partition & 4-Way Plaquette Factorization:**
   - Every link falls cleanly into `bdy | pos | neg` (`diagLinkSide`); `diagReflLink` fixes
     `bdy` pointwise and bijectively swaps `pos ↔ neg`.
   - Every plaquette falls into `bdy | pos | neg | strad`, where every straddling $(0, 3)$
     plaquette on $v \in \{0, N\}$ satisfies `halfTr (U_p) = ∑ c : Fin 4, toVec4 W_+(U_+) c * toVec4 W_+(U_-) c`
     with zero half-link splitting.
3. **Unconditional Diagonal Hyperplane RP & Cauchy–Schwarz (`diamondTorus_diagonal_rp`,
   `diamondTorus_diagonal_rp_cs`):**
   - For all $M, N, L_1, L_2 \ge 1$, all $\beta \ge 0$, and ANY $\Theta_{03}$-invariant
     plaquette sign assignment $\varepsilon$ that is $+1$ on straddling $(0, 3)$ plaquettes:
     `0 ≤ diamondWilsonExpect β ε (fun U => F U * F (diagReflConfig U))` and
     `(diamondWilsonExpect β ε (fun U => F U * G (diagReflConfig U)))^2 ≤ diamondWilsonExpect β ε (fun U => F U * F (diagReflConfig U)) * diamondWilsonExpect β ε (fun U => G U * G (diagReflConfig U))`
     for all bounded measurable $\Lambda_+$-supported observables $F, G$.
4. **Untwisted & $k_{12} = 1$ Spatially Twisted Specializations (`diamondTorus_untwisted_diagonal_rp`,
   `diamondTorus_k12_twisted_diagonal_rp`, `diamondTorus_k12_twisted_diagonal_rp_cs`):**
   - Proves that the $k_{12} = 1$ spatial twist sign (flipping $(1, 2)$-plaquettes at
     $(x_1, x_2) = (0, 0)$) is $\Theta_{03}$-invariant and $+1$ on straddling $(0, 3)$
     plaquettes, so diagonal hyperplane reflection positivity holds verbatim on the
     $k_{12} = 1$ spatially twisted 4D `SU(2)` diamond torus.

## What this does not establish
- Does not establish diagonal hyperplane reflection positivity on the standard
  coordinate-periodic torus $(\mathbb{Z}/2N\mathbb{Z})^4$ (which is false by the
  opposite-boundary shift obstruction).
- Does not compare diamond-torus and standard-torus transfer spectra, and does not
  establish a volume-uniform temporal mass gap (`NeutralJointCut`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge

open scoped BigOperators ENNReal
open MeasureTheory Finset
open MathIR.YM.SU2WilsonMeasureAndGauge
open MathIR.YM.SU2ProductHaarWilsonMeasure.SU2Haar
open MathIR.YM.OsterwalderSeiler
open MathIR.YM.SU24DTorusReflectionPositivityAndLargeField

/-! ### 1. 4D Diamond Torus Geometry and $\Theta_{03}$ Involution -/

/-- Light-cone 2D diamond torus in the `(0, 3)` plane:
`(u, v) ∈ ZMod (2 * M) × ZMod (2 * N)` with `u ≡ v (mod 2)`. -/
abbrev DiamondSite2D (M N : ℕ) :=
  { p : ZMod (2 * M) × ZMod (2 * N) // p.1.val % 2 = p.2.val % 2 }

/-- 4D diamond torus site: light-cone `(0, 3)` plane times periodic `(1, 2)` plane. -/
abbrev DiamondSite (M N L1 L2 : ℕ) :=
  DiamondSite2D M N × ZMod L1 × ZMod L2

/-- Directed link on the 4D diamond torus. -/
abbrev DiamondLink (M N L1 L2 : ℕ) :=
  DiamondSite M N L1 L2 × Fin 4

/-- Oriented plaquette on the 4D diamond torus. -/
abbrev DiamondPlaq (M N L1 L2 : ℕ) :=
  DiamondSite M N L1 L2 × Orient4D

/-- `SU(2)` gauge field configuration on the 4D diamond torus. -/
abbrev DiamondConfig (M N L1 L2 : ℕ) :=
  DiamondLink M N L1 L2 → SU2

/-- Swap directions `0 ↔ 3`, fixing `1` and `2`. -/
def swap03 (μ : Fin 4) : Fin 4 :=
  match μ.val with
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | _ => 0

lemma swap03_0 : swap03 0 = 3 := rfl
lemma swap03_1 : swap03 1 = 1 := rfl
lemma swap03_2 : swap03 2 = 2 := rfl
lemma swap03_3 : swap03 3 = 0 := rfl

lemma swap03_invol (μ : Fin 4) : swap03 (swap03 μ) = μ := by
  fin_cases μ <;> rfl

private lemma zmod_add_one_val_mod_two (K : ℕ) [NeZero K] (a : ZMod (2 * K)) :
    (a + 1).val % 2 = (a.val + 1) % 2 := by
  have h2K : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne K))
  haveI : NeZero (2 * K) := ⟨h2K.ne'⟩
  rw [ZMod.val_add, ZMod.val_one'' (by omega : 2 * K ≠ 1)]
  exact Nat.mod_mod_of_dvd (a.val + 1) (dvd_mul_right 2 K)

private lemma zmod_neg_val_mod_two (K : ℕ) [NeZero K] (a : ZMod (2 * K)) :
    (-a).val % 2 = a.val % 2 := by
  have h2K : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne K))
  haveI : NeZero (2 * K) := ⟨h2K.ne'⟩
  by_cases ha : a = 0
  · simp [ha]
  · rw [ZMod.neg_val, if_neg ha]
    have hlt : a.val < 2 * K := ZMod.val_lt a
    omega

private lemma zmod_sub_one_val_mod_two (K : ℕ) [NeZero K] (a : ZMod (2 * K)) :
    (a - 1).val % 2 = (a.val + 1) % 2 := by
  have h2K : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne K))
  haveI : NeZero (2 * K) := ⟨h2K.ne'⟩
  have hsub : a - 1 = -((-a) + 1) := by ring
  rw [hsub, zmod_neg_val_mod_two K, zmod_add_one_val_mod_two K, Nat.add_mod,
    zmod_neg_val_mod_two K, ← Nat.add_mod]

/-- Lattice unit step along direction `μ : Fin 4` on `DiamondSite M N L1 L2`. -/
def stepSite {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (x : DiamondSite M N L1 L2) (μ : Fin 4) : DiamondSite M N L1 L2 :=
  match μ.val with
  | 0 =>
      (⟨(x.1.1.1 + 1, x.1.1.2 + 1), by
        rw [zmod_add_one_val_mod_two M, zmod_add_one_val_mod_two N, Nat.add_mod,
          x.1.2, ← Nat.add_mod]⟩, x.2)
  | 1 => (x.1, (x.2.1 + 1, x.2.2))
  | 2 => (x.1, (x.2.1, x.2.2 + 1))
  | _ =>
      (⟨(x.1.1.1 + 1, x.1.1.2 - 1), by
        rw [zmod_add_one_val_mod_two M, zmod_sub_one_val_mod_two N, Nat.add_mod,
          x.1.2, ← Nat.add_mod]⟩, x.2)

/-- Diagonal hyperplane reflection `Θ_{03} : (u, v, x₁, x₂) ↦ (u, -v, x₁, x₂)`. -/
def diagReflSite {M N L1 L2 : ℕ} [NeZero N]
    (x : DiamondSite M N L1 L2) : DiamondSite M N L1 L2 :=
  (⟨(x.1.1.1, -x.1.1.2), by rw [zmod_neg_val_mod_two N, x.1.2]⟩, x.2)

lemma diagReflSite_invol {M N L1 L2 : ℕ} [NeZero N] (x : DiamondSite M N L1 L2) :
    diagReflSite (diagReflSite x) = x := by
  rcases x with ⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩
  apply Prod.ext
  · apply Subtype.ext
    simp [diagReflSite]
  · rfl

lemma diagReflSite_stepSite {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (x : DiamondSite M N L1 L2) (μ : Fin 4) :
    diagReflSite (stepSite x μ) = stepSite (diagReflSite x) (swap03 μ) := by
  rcases x with ⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩
  fin_cases μ
  · apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · rfl
      · change -(v + 1) = -v - 1; ring
    · rfl
  · rfl
  · rfl
  · apply Prod.ext
    · apply Subtype.ext; apply Prod.ext
      · rfl
      · change -(v - 1) = -v + 1; ring
    · rfl

/-- Diagonal reflection on directed links. -/
def diagReflLink {M N L1 L2 : ℕ} [NeZero N]
    (l : DiamondLink M N L1 L2) : DiamondLink M N L1 L2 :=
  (diagReflSite l.1, swap03 l.2)

lemma diagReflLink_invol {M N L1 L2 : ℕ} [NeZero N] (l : DiamondLink M N L1 L2) :
    diagReflLink (diagReflLink l) = l := by
  rcases l with ⟨x, μ⟩
  simp [diagReflLink, diagReflSite_invol, swap03_invol]

/-- Diagonal reflection on `SU(2)` gauge configurations. -/
def diagReflConfig {M N L1 L2 : ℕ} [NeZero N]
    (U : DiamondConfig M N L1 L2) : DiamondConfig M N L1 L2 :=
  fun l => U (diagReflLink l)

lemma diagReflConfig_invol {M N L1 L2 : ℕ} [NeZero N] (U : DiamondConfig M N L1 L2) :
    diagReflConfig (diagReflConfig U) = U := by
  funext l
  simp [diagReflConfig, diagReflLink_invol]

/-- Plaquette holonomy `U(x, μ) * U(x + e_μ, ν) * U(x + e_ν, μ)⁻¹ * U(x, ν)⁻¹`. -/
def diamondPlaqHolonomy {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (U : DiamondConfig M N L1 L2) (p : DiamondPlaq M N L1 L2) : SU2 :=
  let x := p.1
  let μ := p.2.1.1
  let ν := p.2.1.2
  U (x, μ) * U (stepSite x μ, ν) * (U (stepSite x ν, μ))⁻¹ * (U (x, ν))⁻¹

/-- Orientation reflection under `swap03` (keeping `μ < ν`). -/
def swap03Orient (o : Orient4D) : Orient4D :=
  let a := swap03 o.1.1
  let b := swap03 o.1.2
  if h : a < b then ⟨(a, b), h⟩
  else ⟨(b, a), by
    have hne : a ≠ b := by
      intro heq
      have := congrArg swap03 heq
      rw [swap03_invol, swap03_invol] at this
      exact o.2.ne this
    exact lt_of_le_of_ne (not_lt.mp h) hne.symm⟩

lemma swap03Orient_invol (o : Orient4D) : swap03Orient (swap03Orient o) = o := by
  rcases o with ⟨⟨μ, ν⟩, hμν⟩
  fin_cases μ <;> fin_cases ν <;> first | exact absurd hμν (by decide) | rfl

/-- Diagonal reflection on oriented plaquettes. -/
def diagReflPlaq {M N L1 L2 : ℕ} [NeZero N]
    (p : DiamondPlaq M N L1 L2) : DiamondPlaq M N L1 L2 :=
  (diagReflSite p.1, swap03Orient p.2)

lemma diagReflPlaq_invol {M N L1 L2 : ℕ} [NeZero N] (p : DiamondPlaq M N L1 L2) :
    diagReflPlaq (diagReflPlaq p) = p := by
  rcases p with ⟨x, o⟩
  simp [diagReflPlaq, diagReflSite_invol, swap03Orient_invol]

/-- Exact covariance of `SU2.halfTr` of plaquette holonomy under `diagReflConfig`:
reversing `(μ, ν)` inverts the holonomy, leaving `SU2.halfTr` unchanged. -/
lemma halfTr_diamondPlaqHolonomy_diagRefl {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (U : DiamondConfig M N L1 L2) (p : DiamondPlaq M N L1 L2) :
    SU2.halfTr (diamondPlaqHolonomy (diagReflConfig U) p) =
      SU2.halfTr (diamondPlaqHolonomy U (diagReflPlaq p)) := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hstep1 := diagReflSite_stepSite x μ
  have hstep2 := diagReflSite_stepSite x ν
  have hinv_eq (a b c d : SU2) :
      SU2.halfTr (a * b * c⁻¹ * d⁻¹) = SU2.halfTr (d * c * b⁻¹ * a⁻¹) := by
    rw [← SU24DTorusReflectionPositivityAndLargeField.SU2.halfTr_inv]
    congr 1
    simp [mul_assoc]
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  all_goals
    dsimp only [diamondPlaqHolonomy, diagReflConfig, diagReflPlaq, diagReflLink,
      swap03Orient, swap03]
    simp only [hstep1, hstep2, swap03]
  · exact hinv_eq _ _ _ _
  · exact hinv_eq _ _ _ _
  · exact hinv_eq _ _ _ _
  · rfl
  · exact hinv_eq _ _ _ _
  · exact hinv_eq _ _ _ _

/-! ### 2. Exact 3-Way Link Partition (`bdy | pos | neg`) with Zero Cut Links -/

/-- Three-way partition of diamond-torus links across `H_0 ∪ H_N`. -/
inductive DiagSide
  | bdy
  | pos
  | neg
  deriving DecidableEq

/-- Side classification of a link `(x, μ)` by `v = x.1.1.2.val`. -/
def diagLinkSide {M N L1 L2 : ℕ} (l : DiamondLink M N L1 L2) : DiagSide :=
  let v := l.1.1.1.2.val
  match l.2.val with
  | 0 => if v < N then .pos else .neg
  | 1 => if v = 0 ∨ v = N then .bdy else if v < N then .pos else .neg
  | 2 => if v = 0 ∨ v = N then .bdy else if v < N then .pos else .neg
  | _ => if 1 ≤ v ∧ v ≤ N then .pos else .neg

private lemma diagLinkSide_0 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2) {μ : Fin 4} (hμ : μ.val = 0) :
    diagLinkSide (x, μ) = if x.1.1.2.val < N then .pos else .neg := by
  unfold diagLinkSide; rw [hμ]; rfl
private lemma diagLinkSide_1 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2) {μ : Fin 4} (hμ : μ.val = 1) :
    diagLinkSide (x, μ) =
      if x.1.1.2.val = 0 ∨ x.1.1.2.val = N then .bdy
      else if x.1.1.2.val < N then .pos else .neg := by
  unfold diagLinkSide; rw [hμ]; rfl
private lemma diagLinkSide_2 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2) {μ : Fin 4} (hμ : μ.val = 2) :
    diagLinkSide (x, μ) =
      if x.1.1.2.val = 0 ∨ x.1.1.2.val = N then .bdy
      else if x.1.1.2.val < N then .pos else .neg := by
  unfold diagLinkSide; rw [hμ]; rfl
private lemma diagLinkSide_3 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2) {μ : Fin 4} (hμ : μ.val = 3) :
    diagLinkSide (x, μ) = if 1 ≤ x.1.1.2.val ∧ x.1.1.2.val ≤ N then .pos else .neg := by
  unfold diagLinkSide; rw [hμ]; rfl

private lemma zmod_neg_val_eq {K : ℕ} [NeZero K] (a : ZMod (2 * K)) :
    (a.val = 0 → (-a).val = 0) ∧
    (a.val = K → (-a).val = K) ∧
    (0 < a.val → (-a).val = 2 * K - a.val) := by
  have h2K : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne K))
  haveI : NeZero (2 * K) := ⟨h2K.ne'⟩
  have hKpos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have ha0 : a = 0 := by rw [← ZMod.natCast_zmod_val a, h0]; simp
    simp [ha0]
  · intro hK
    have ha0 : a ≠ 0 := by intro h; rw [h, ZMod.val_zero] at hK; omega
    rw [ZMod.neg_val, if_neg ha0, hK]; omega
  · intro hpos
    have ha0 : a ≠ 0 := by intro h; rw [h, ZMod.val_zero] at hpos; omega
    rw [ZMod.neg_val, if_neg ha0]

/-- Every boundary link is fixed pointwise by `diagReflLink`. -/
lemma diagReflLink_eq_self_of_bdy {M N L1 L2 : ℕ} [NeZero N]
    {l : DiamondLink M N L1 L2} (h : diagLinkSide l = .bdy) :
    diagReflLink l = l := by
  rcases l with ⟨⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩, μ⟩
  have h2N : 0 < 2 * N := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hneg_eq : v.val = 0 ∨ v.val = N → -v = v := by
    intro hv
    apply ZMod.val_injective (2 * N)
    rcases hv with h0 | hN
    · rw [(zmod_neg_val_eq v).1 h0, h0]
    · rw [(zmod_neg_val_eq v).2.1 hN, hN]
  fin_cases μ <;> dsimp only at *
  · rw [diagLinkSide_0 _ rfl] at h; split_ifs at h
  · rw [diagLinkSide_1 _ rfl] at h
    have hv : v.val = 0 ∨ v.val = N := by split_ifs at h with h1; exact h1
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext; apply Prod.ext
        · rfl
        · change -v = v; exact hneg_eq hv
      · rfl
    · rfl
  · rw [diagLinkSide_2 _ rfl] at h
    have hv : v.val = 0 ∨ v.val = N := by split_ifs at h with h1; exact h1
    apply Prod.ext
    · apply Prod.ext
      · apply Subtype.ext; apply Prod.ext
        · rfl
        · change -v = v; exact hneg_eq hv
      · rfl
    · rfl
  · rw [diagLinkSide_3 _ rfl] at h; split_ifs at h

/-- `diagReflLink` maps every `pos` link to a `neg` link. -/
lemma diagLinkSide_diagReflLink_of_pos {M N L1 L2 : ℕ} [NeZero N]
    {l : DiamondLink M N L1 L2} (h : diagLinkSide l = .pos) :
    diagLinkSide (diagReflLink l) = .neg := by
  rcases l with ⟨⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩, μ⟩
  have h2N : 0 < 2 * N := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hvlt : v.val < 2 * N := ZMod.val_lt v
  have hneg := zmod_neg_val_eq v
  fin_cases μ <;> dsimp only at *
  · rw [diagLinkSide_0 _ rfl] at h
    have hv : v.val < N := by split_ifs at h with h1; exact h1
    change diagLinkSide (diagReflSite _, (3 : Fin 4)) = .neg
    rw [diagLinkSide_3 _ rfl]
    change (if 1 ≤ (-v).val ∧ (-v).val ≤ N then DiagSide.pos else DiagSide.neg) = .neg
    by_cases hv0 : v.val = 0
    · rw [hneg.1 hv0, if_neg (by omega)]
    · rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagLinkSide_1 _ rfl] at h; dsimp only at h
    have hv : 0 < v.val ∧ v.val < N := by split_ifs at h with h1 h2; omega
    change diagLinkSide (diagReflSite _, (1 : Fin 4)) = .neg
    rw [diagLinkSide_1 _ rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagSide.bdy else if (-v).val < N then DiagSide.pos else DiagSide.neg) = .neg
    rw [hneg.2.2 hv.1]; split_ifs <;> first | rfl | omega
  · rw [diagLinkSide_2 _ rfl] at h; dsimp only at h
    have hv : 0 < v.val ∧ v.val < N := by split_ifs at h with h1 h2; omega
    change diagLinkSide (diagReflSite _, (2 : Fin 4)) = .neg
    rw [diagLinkSide_2 _ rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagSide.bdy else if (-v).val < N then DiagSide.pos else DiagSide.neg) = .neg
    rw [hneg.2.2 hv.1]; split_ifs <;> first | rfl | omega
  · rw [diagLinkSide_3 _ rfl] at h
    have hv : 1 ≤ v.val ∧ v.val ≤ N := by split_ifs at h with h1; exact h1
    change diagLinkSide (diagReflSite _, (0 : Fin 4)) = .neg
    rw [diagLinkSide_0 _ rfl]
    change (if (-v).val < N then DiagSide.pos else DiagSide.neg) = .neg
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega

/-- `diagReflLink` maps every `neg` link to a `pos` link. -/
lemma diagLinkSide_diagReflLink_of_neg {M N L1 L2 : ℕ} [NeZero N]
    {l : DiamondLink M N L1 L2} (h : diagLinkSide l = .neg) :
    diagLinkSide (diagReflLink l) = .pos := by
  rcases l with ⟨⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩, μ⟩
  have h2N : 0 < 2 * N := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hvlt : v.val < 2 * N := ZMod.val_lt v
  have hneg := zmod_neg_val_eq v
  fin_cases μ <;> dsimp only at *
  · rw [diagLinkSide_0 _ rfl] at h; dsimp only at h
    have hv : N ≤ v.val := by split_ifs at h with h1; omega
    change diagLinkSide (diagReflSite _, (3 : Fin 4)) = .pos
    rw [diagLinkSide_3 _ rfl]
    change (if 1 ≤ (-v).val ∧ (-v).val ≤ N then DiagSide.pos else DiagSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagLinkSide_1 _ rfl] at h; dsimp only at h
    have hv : N < v.val := by split_ifs at h with h1 h2; omega
    change diagLinkSide (diagReflSite _, (1 : Fin 4)) = .pos
    rw [diagLinkSide_1 _ rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagSide.bdy else if (-v).val < N then DiagSide.pos else DiagSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagLinkSide_2 _ rfl] at h; dsimp only at h
    have hv : N < v.val := by split_ifs at h with h1 h2; omega
    change diagLinkSide (diagReflSite _, (2 : Fin 4)) = .pos
    rw [diagLinkSide_2 _ rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagSide.bdy else if (-v).val < N then DiagSide.pos else DiagSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagLinkSide_3 _ rfl] at h; dsimp only at h
    have hv : v.val = 0 ∨ N < v.val := by split_ifs at h with h1; omega
    change diagLinkSide (diagReflSite _, (0 : Fin 4)) = .pos
    rw [diagLinkSide_0 _ rfl]
    change (if (-v).val < N then DiagSide.pos else DiagSide.neg) = .pos
    rcases hv with hv0 | hvgt
    · rw [hneg.1 hv0, if_pos (by omega)]
    · rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega

/-! ### 3. Measure-Preserving Configuration Splitting `(bdy, pos, pos) ≃ DiamondConfig` -/

abbrev BdyLink (M N L1 L2 : ℕ) := { l : DiamondLink M N L1 L2 // diagLinkSide l = .bdy }
abbrev PosLink (M N L1 L2 : ℕ) := { l : DiamondLink M N L1 L2 // diagLinkSide l = .pos }

abbrev BdyConfig (M N L1 L2 : ℕ) := BdyLink M N L1 L2 → SU2
abbrev PosConfig (M N L1 L2 : ℕ) := PosLink M N L1 L2 → SU2

/-- Reassemble a full `DiamondConfig` from `(ωb, ωp, ωm)` where `ωm` lives on reflected `pos` links. -/
def diagAssemble {M N L1 L2 : ℕ} [NeZero N]
    (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2) :
    DiamondConfig M N L1 L2 :=
  fun l =>
    match hs : diagLinkSide l with
    | .bdy => ωb ⟨l, hs⟩
    | .pos => ωp ⟨l, hs⟩
    | .neg => ωm ⟨diagReflLink l, diagLinkSide_diagReflLink_of_neg hs⟩

private lemma diagAssemble_bdy {M N L1 L2 : ℕ} [NeZero N]
    (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2)
    (l : DiamondLink M N L1 L2) (hl : diagLinkSide l = .bdy) :
    diagAssemble ωb ωp ωm l = ωb ⟨l, hl⟩ := by
  unfold diagAssemble
  split <;> first | rfl | (next h => rw [hl] at h; cases h)

private lemma diagAssemble_pos {M N L1 L2 : ℕ} [NeZero N]
    (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2)
    (l : DiamondLink M N L1 L2) (hl : diagLinkSide l = .pos) :
    diagAssemble ωb ωp ωm l = ωp ⟨l, hl⟩ := by
  unfold diagAssemble
  split <;> first | rfl | (next h => rw [hl] at h; cases h)

private lemma diagAssemble_neg {M N L1 L2 : ℕ} [NeZero N]
    (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2)
    (l : DiamondLink M N L1 L2) (hl : diagLinkSide l = .neg) :
    diagAssemble ωb ωp ωm l = ωm ⟨diagReflLink l, diagLinkSide_diagReflLink_of_neg hl⟩ := by
  unfold diagAssemble
  split <;> first | rfl | (next h => rw [hl] at h; cases h)

/-- Exact reflection covariance of `diagAssemble`: `diagReflConfig` swaps `ωp ↔ ωm` and fixes `ωb`! -/
lemma diagReflConfig_diagAssemble {M N L1 L2 : ℕ} [NeZero N]
    (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2) :
    diagReflConfig (diagAssemble ωb ωp ωm) = diagAssemble ωb ωm ωp := by
  funext l
  dsimp only [diagReflConfig]
  cases hs : diagLinkSide l with
  | bdy =>
      have heq := diagReflLink_eq_self_of_bdy hs
      rw [diagAssemble_bdy ωb ωm ωp l hs, diagAssemble_bdy ωb ωp ωm (diagReflLink l) (by rw [heq, hs])]
      congr 1; exact Subtype.ext heq
  | pos =>
      have hs' : diagLinkSide (diagReflLink l) = .neg := diagLinkSide_diagReflLink_of_pos hs
      rw [diagAssemble_pos ωb ωm ωp l hs, diagAssemble_neg ωb ωp ωm (diagReflLink l) hs']
      congr 1; exact Subtype.ext (diagReflLink_invol l)
  | neg =>
      have hs' : diagLinkSide (diagReflLink l) = .pos := diagLinkSide_diagReflLink_of_neg hs
      rw [diagAssemble_neg ωb ωm ωp l hs, diagAssemble_pos ωb ωp ωm (diagReflLink l) hs']

private def diagLinkSplitTo {M N L1 L2 : ℕ} [NeZero N] :
    (BdyLink M N L1 L2 ⊕ (PosLink M N L1 L2 ⊕ PosLink M N L1 L2)) → DiamondLink M N L1 L2
  | .inl l => l.1
  | .inr (.inl l) => l.1
  | .inr (.inr l) => diagReflLink l.1

private def diagLinkSplitInv {M N L1 L2 : ℕ} [NeZero N] (l : DiamondLink M N L1 L2) :
    (BdyLink M N L1 L2 ⊕ (PosLink M N L1 L2 ⊕ PosLink M N L1 L2)) :=
  match hs : diagLinkSide l with
  | .bdy => .inl ⟨l, hs⟩
  | .pos => .inr (.inl ⟨l, hs⟩)
  | .neg => .inr (.inr ⟨diagReflLink l, diagLinkSide_diagReflLink_of_neg hs⟩)

/-- Explicit bijection `BdyLink ⊕ (PosLink ⊕ PosLink) ≃ DiamondLink`. -/
def diagLinkSplitEquiv (M N L1 L2 : ℕ) [NeZero N] :
    (BdyLink M N L1 L2 ⊕ (PosLink M N L1 L2 ⊕ PosLink M N L1 L2)) ≃
      DiamondLink M N L1 L2 where
  toFun := diagLinkSplitTo
  invFun := diagLinkSplitInv
  left_inv x := by
    rcases x with ⟨l, hl⟩ | ⟨l, hl⟩ | ⟨l, hl⟩
    · dsimp only [diagLinkSplitTo, diagLinkSplitInv]; split <;> first | rfl | (next h => rw [hl] at h; cases h)
    · dsimp only [diagLinkSplitTo, diagLinkSplitInv]; split <;> first | rfl | (next h => rw [hl] at h; cases h)
    · have hn : diagLinkSide (diagReflLink l) = .neg := diagLinkSide_diagReflLink_of_pos hl
      dsimp only [diagLinkSplitTo, diagLinkSplitInv]
      split
      · next h => rw [hn] at h; cases h
      · next h => rw [hn] at h; cases h
      · congr 2; exact Subtype.ext (diagReflLink_invol l)
  right_inv l := by
    unfold diagLinkSplitInv
    split <;> simp [diagLinkSplitTo, diagReflLink_invol]

/-- Product Haar measure on any finite link index type. -/
def dProdHaar (ι : Type*) [Fintype ι] : Measure (ι → SU2) :=
  Measure.pi fun _ : ι => su2Haar

instance isProb_dProdHaar (ι : Type*) [Fintype ι] : IsProbabilityMeasure (dProdHaar ι) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `diagAssemble` is measure-preserving from `dProdHaar BdyLink ⊗ (dProdHaar PosLink ⊗ dProdHaar PosLink)`
to `dProdHaar DiamondLink`. -/
lemma measurePreserving_diagAssemble (M N L1 L2 : ℕ) [NeZero M] [NeZero N] [NeZero L1] [NeZero L2] :
    MeasurePreserving
      (fun p : BdyConfig M N L1 L2 × (PosConfig M N L1 L2 × PosConfig M N L1 L2) =>
        diagAssemble p.1 p.2.1 p.2.2)
      ((dProdHaar (BdyLink M N L1 L2)).prod
        ((dProdHaar (PosLink M N L1 L2)).prod (dProdHaar (PosLink M N L1 L2))))
      (dProdHaar (DiamondLink M N L1 L2)) := by
  let e := diagLinkSplitEquiv M N L1 L2
  have h1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : PosLink M N L1 L2 ⊕ PosLink M N L1 L2 => SU2)).symm
      ((dProdHaar (PosLink M N L1 L2)).prod (dProdHaar (PosLink M N L1 L2)))
      (dProdHaar (PosLink M N L1 L2 ⊕ PosLink M N L1 L2)) :=
    (measurePreserving_sumPiEquivProdPi (fun _ => su2Haar)).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : BdyLink M N L1 L2 ⊕ (PosLink M N L1 L2 ⊕ PosLink M N L1 L2) => SU2)).symm
      ((dProdHaar (BdyLink M N L1 L2)).prod (dProdHaar (PosLink M N L1 L2 ⊕ PosLink M N L1 L2)))
      (dProdHaar (BdyLink M N L1 L2 ⊕ (PosLink M N L1 L2 ⊕ PosLink M N L1 L2))) :=
    (measurePreserving_sumPiEquivProdPi (fun _ => su2Haar)).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : DiamondLink M N L1 L2 => SU2) e)
      (dProdHaar (BdyLink M N L1 L2 ⊕ (PosLink M N L1 L2 ⊕ PosLink M N L1 L2)))
      (dProdHaar (DiamondLink M N L1 L2)) :=
    measurePreserving_piCongrLeft (fun _ => su2Haar) e
  have hcomp := (h3.comp h2).comp ((MeasurePreserving.id _).prod h1)
  convert hcomp using 1
  funext ⟨ωb, ωp, ωm⟩
  funext l
  change diagAssemble ωb ωp ωm l = _
  simp only [Function.comp_apply, Prod.map_apply, id_eq, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, cast_eq, MeasurableEquiv.sumPiEquivProdPi,
    MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.sumPiEquivProdPi_symm_apply,
    e, diagLinkSplitEquiv, Equiv.coe_fn_symm_mk]
  unfold diagAssemble diagLinkSplitInv
  split <;> rfl

/-! ### 4. Exact 4-Way Plaquette Partition (`bdy | pos | neg | strad`) and Straddling Factorization -/

/-- Four-way partition of diamond-torus plaquettes across `H_0 ∪ H_N`. -/
inductive DiagPlaqSide
  | bdy
  | pos
  | neg
  | strad
  deriving DecidableEq

/-- Side classification of a plaquette `p = (x, (μ, ν))` by `v = x.1.1.2.val`. -/
def diagPlaqSide {M N L1 L2 : ℕ} (p : DiamondPlaq M N L1 L2) : DiagPlaqSide :=
  let v := p.1.1.1.2.val
  match p.2.1.1.val, p.2.1.2.val with
  | 0, 3 => if v = 0 ∨ v = N then .strad else if v < N then .pos else .neg
  | 0, 1 => if v < N then .pos else .neg
  | 0, 2 => if v < N then .pos else .neg
  | 1, 3 => if 1 ≤ v ∧ v ≤ N then .pos else .neg
  | 2, 3 => if 1 ≤ v ∧ v ≤ N then .pos else .neg
  | 1, 2 => if v = 0 ∨ v = N then .bdy else if v < N then .pos else .neg
  | _, _ => .bdy

private lemma diagPlaqSide_01 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2)
    {o : Orient4D} (h1 : o.1.1.val = 0) (h2 : o.1.2.val = 1) :
    diagPlaqSide (x, o) = if x.1.1.2.val < N then .pos else .neg := by
  simp only [diagPlaqSide, h1, h2]
private lemma diagPlaqSide_02 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2)
    {o : Orient4D} (h1 : o.1.1.val = 0) (h2 : o.1.2.val = 2) :
    diagPlaqSide (x, o) = if x.1.1.2.val < N then .pos else .neg := by
  simp only [diagPlaqSide, h1, h2]
private lemma diagPlaqSide_03 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2)
    {o : Orient4D} (h1 : o.1.1.val = 0) (h2 : o.1.2.val = 3) :
    diagPlaqSide (x, o) =
      if x.1.1.2.val = 0 ∨ x.1.1.2.val = N then .strad
      else if x.1.1.2.val < N then .pos else .neg := by
  simp only [diagPlaqSide, h1, h2]
private lemma diagPlaqSide_12 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2)
    {o : Orient4D} (h1 : o.1.1.val = 1) (h2 : o.1.2.val = 2) :
    diagPlaqSide (x, o) =
      if x.1.1.2.val = 0 ∨ x.1.1.2.val = N then .bdy
      else if x.1.1.2.val < N then .pos else .neg := by
  simp only [diagPlaqSide, h1, h2]
private lemma diagPlaqSide_13 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2)
    {o : Orient4D} (h1 : o.1.1.val = 1) (h2 : o.1.2.val = 3) :
    diagPlaqSide (x, o) = if 1 ≤ x.1.1.2.val ∧ x.1.1.2.val ≤ N then .pos else .neg := by
  simp only [diagPlaqSide, h1, h2]
private lemma diagPlaqSide_23 {M N L1 L2 : ℕ} (x : DiamondSite M N L1 L2)
    {o : Orient4D} (h1 : o.1.1.val = 2) (h2 : o.1.2.val = 3) :
    diagPlaqSide (x, o) = if 1 ≤ x.1.1.2.val ∧ x.1.1.2.val ≤ N then .pos else .neg := by
  simp only [diagPlaqSide, h1, h2]

/-- `diagReflPlaq` maps `pos` plaquettes to `neg` plaquettes. -/
lemma diagPlaqSide_diagReflPlaq_of_pos {M N L1 L2 : ℕ} [NeZero N]
    {p : DiamondPlaq M N L1 L2} (h : diagPlaqSide p = .pos) :
    diagPlaqSide (diagReflPlaq p) = .neg := by
  rcases p with ⟨⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩, ⟨⟨μ, ν⟩, hμν⟩⟩
  have h2N : 0 < 2 * N := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hvlt : v.val < 2 * N := ZMod.val_lt v
  have hneg := zmod_neg_val_eq v
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  · rw [diagPlaqSide_01 _ rfl rfl] at h
    have hv : v.val < N := by split_ifs at h with h1; exact h1
    change diagPlaqSide (diagReflSite _, ⟨(1, 3), by decide⟩) = .neg
    rw [diagPlaqSide_13 _ rfl rfl]
    change (if 1 ≤ (-v).val ∧ (-v).val ≤ N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .neg
    by_cases hv0 : v.val = 0
    · rw [hneg.1 hv0, if_neg (by omega)]
    · rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_02 _ rfl rfl] at h
    have hv : v.val < N := by split_ifs at h with h1; exact h1
    change diagPlaqSide (diagReflSite _, ⟨(2, 3), by decide⟩) = .neg
    rw [diagPlaqSide_23 _ rfl rfl]
    change (if 1 ≤ (-v).val ∧ (-v).val ≤ N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .neg
    by_cases hv0 : v.val = 0
    · rw [hneg.1 hv0, if_neg (by omega)]
    · rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_03 _ rfl rfl] at h; dsimp only at h
    have hv : 0 < v.val ∧ v.val < N := by split_ifs at h with h1 h2; omega
    change diagPlaqSide (diagReflSite _, ⟨(0, 3), by decide⟩) = .neg
    rw [diagPlaqSide_03 _ rfl rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagPlaqSide.strad else if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .neg
    rw [hneg.2.2 hv.1]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_12 _ rfl rfl] at h; dsimp only at h
    have hv : 0 < v.val ∧ v.val < N := by split_ifs at h with h1 h2; omega
    change diagPlaqSide (diagReflSite _, ⟨(1, 2), by decide⟩) = .neg
    rw [diagPlaqSide_12 _ rfl rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagPlaqSide.bdy else if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .neg
    rw [hneg.2.2 hv.1]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_13 _ rfl rfl] at h
    have hv : 1 ≤ v.val ∧ v.val ≤ N := by split_ifs at h with h1; exact h1
    change diagPlaqSide (diagReflSite _, ⟨(0, 1), by decide⟩) = .neg
    rw [diagPlaqSide_01 _ rfl rfl]
    change (if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .neg
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_23 _ rfl rfl] at h
    have hv : 1 ≤ v.val ∧ v.val ≤ N := by split_ifs at h with h1; exact h1
    change diagPlaqSide (diagReflSite _, ⟨(0, 2), by decide⟩) = .neg
    rw [diagPlaqSide_02 _ rfl rfl]
    change (if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .neg
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega

/-- `diagReflPlaq` maps `neg` plaquettes to `pos` plaquettes. -/
lemma diagPlaqSide_diagReflPlaq_of_neg {M N L1 L2 : ℕ} [NeZero N]
    {p : DiamondPlaq M N L1 L2} (h : diagPlaqSide p = .neg) :
    diagPlaqSide (diagReflPlaq p) = .pos := by
  rcases p with ⟨⟨⟨⟨u, v⟩, hp⟩, ⟨x1, x2⟩⟩, ⟨⟨μ, ν⟩, hμν⟩⟩
  have h2N : 0 < 2 * N := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne N))
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hvlt : v.val < 2 * N := ZMod.val_lt v
  have hneg := zmod_neg_val_eq v
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  · rw [diagPlaqSide_01 _ rfl rfl] at h; dsimp only at h
    have hv : N ≤ v.val := by split_ifs at h with h1; omega
    change diagPlaqSide (diagReflSite _, ⟨(1, 3), by decide⟩) = .pos
    rw [diagPlaqSide_13 _ rfl rfl]
    change (if 1 ≤ (-v).val ∧ (-v).val ≤ N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_02 _ rfl rfl] at h; dsimp only at h
    have hv : N ≤ v.val := by split_ifs at h with h1; omega
    change diagPlaqSide (diagReflSite _, ⟨(2, 3), by decide⟩) = .pos
    rw [diagPlaqSide_23 _ rfl rfl]
    change (if 1 ≤ (-v).val ∧ (-v).val ≤ N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_03 _ rfl rfl] at h; dsimp only at h
    have hv : N < v.val := by split_ifs at h with h1 h2; omega
    change diagPlaqSide (diagReflSite _, ⟨(0, 3), by decide⟩) = .pos
    rw [diagPlaqSide_03 _ rfl rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagPlaqSide.strad else if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_12 _ rfl rfl] at h; dsimp only at h
    have hv : N < v.val := by split_ifs at h with h1 h2; omega
    change diagPlaqSide (diagReflSite _, ⟨(1, 2), by decide⟩) = .pos
    rw [diagPlaqSide_12 _ rfl rfl]
    change (if (-v).val = 0 ∨ (-v).val = N then DiagPlaqSide.bdy else if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .pos
    rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_13 _ rfl rfl] at h; dsimp only at h
    have hv : v.val = 0 ∨ N < v.val := by split_ifs at h with h1; omega
    change diagPlaqSide (diagReflSite _, ⟨(0, 1), by decide⟩) = .pos
    rw [diagPlaqSide_01 _ rfl rfl]
    change (if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .pos
    rcases hv with hv0 | hvgt
    · rw [hneg.1 hv0, if_pos (by omega)]
    · rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega
  · rw [diagPlaqSide_23 _ rfl rfl] at h; dsimp only at h
    have hv : v.val = 0 ∨ N < v.val := by split_ifs at h with h1; omega
    change diagPlaqSide (diagReflSite _, ⟨(0, 2), by decide⟩) = .pos
    rw [diagPlaqSide_02 _ rfl rfl]
    change (if (-v).val < N then DiagPlaqSide.pos else DiagPlaqSide.neg) = .pos
    rcases hv with hv0 | hvgt
    · rw [hneg.1 hv0, if_pos (by omega)]
    · rw [hneg.2.2 (by omega)]; split_ifs <;> first | rfl | omega

/-- Every `bdy` plaquette depends ONLY on `ωb` (independent of `ωp` and `ωm`). -/
lemma diamondPlaqHolonomy_bdy_indep {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    {p : DiamondPlaq M N L1 L2} (hp : diagPlaqSide p = .bdy)
    (ωb : BdyConfig M N L1 L2) (ωp ωm ωp' ωm' : PosConfig M N L1 L2) :
    diamondPlaqHolonomy (diagAssemble ωb ωp ωm) p =
      diamondPlaqHolonomy (diagAssemble ωb ωp' ωm') p := by
  rcases p with ⟨⟨⟨⟨u, v⟩, hpar⟩, ⟨x1, x2⟩⟩, ⟨⟨μ, ν⟩, hμν⟩⟩
  have h1 : ∀ l : DiamondLink M N L1 L2, diagLinkSide l = .bdy →
      diagAssemble ωb ωp ωm l = diagAssemble ωb ωp' ωm' l := fun l hl => by
    rw [diagAssemble_bdy ωb ωp ωm l hl, diagAssemble_bdy ωb ωp' ωm' l hl]
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  · rw [diagPlaqSide_01 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_02 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_03 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_12 _ rfl rfl] at hp
    have hv : v.val = 0 ∨ v.val = N := by split_ifs at hp with h1; exact h1
    dsimp only [diamondPlaqHolonomy]
    rw [h1 _ (by rw [diagLinkSide_1 _ rfl]; exact if_pos hv),
      h1 _ (by rw [diagLinkSide_2 _ rfl]; exact if_pos hv),
      h1 _ (by rw [diagLinkSide_1 _ rfl]; exact if_pos hv),
      h1 _ (by rw [diagLinkSide_2 _ rfl]; exact if_pos hv)]
  · rw [diagPlaqSide_13 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_23 _ rfl rfl] at hp; split_ifs at hp

private lemma zmod_add_one_val_lt_of_lt {K : ℕ} [NeZero K] {v : ZMod (2 * K)} (hv : v.val < K) :
    (v + 1).val = v.val + 1 := by
  have h2K : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne K))
  haveI : NeZero (2 * K) := ⟨h2K.ne'⟩
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  rw [ZMod.val_add, ZMod.val_one'' (by omega : 2 * K ≠ 1)]
  exact Nat.mod_eq_of_lt (by omega)

private lemma zmod_sub_one_val_of_pos {K : ℕ} [NeZero K] {v : ZMod (2 * K)} (hv : 1 ≤ v.val) :
    (v - 1).val = v.val - 1 := by
  have h2K : 0 < 2 * K := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne K))
  haveI : NeZero (2 * K) := ⟨h2K.ne'⟩
  have hlt : v.val < 2 * K := ZMod.val_lt v
  have hcast : (v - 1 : ZMod (2 * K)) = ((v.val - 1 : ℕ) : ZMod (2 * K)) := by
    have hv_eq : v = (v.val : ZMod (2 * K)) := (ZMod.natCast_zmod_val v).symm
    have h1 : (v.val : ℕ) = (v.val - 1) + 1 := by omega
    conv_lhs => rw [hv_eq, h1]
    push_cast; ring
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

/-- Every `pos` plaquette depends ONLY on `(ωb, ωp)` (independent of `ωm`). -/
lemma diamondPlaqHolonomy_pos_indep {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    {p : DiamondPlaq M N L1 L2} (hp : diagPlaqSide p = .pos)
    (ωb : BdyConfig M N L1 L2) (ωp ωm ωm' : PosConfig M N L1 L2) :
    diamondPlaqHolonomy (diagAssemble ωb ωp ωm) p =
      diamondPlaqHolonomy (diagAssemble ωb ωp ωm') p := by
  rcases p with ⟨⟨⟨⟨u, v⟩, hpar⟩, ⟨x1, x2⟩⟩, ⟨⟨μ, ν⟩, hμν⟩⟩
  have hnotneg : ∀ l : DiamondLink M N L1 L2, diagLinkSide l ≠ .neg →
      diagAssemble ωb ωp ωm l = diagAssemble ωb ωp ωm' l := fun l hl => by
    cases hs : diagLinkSide l with
    | bdy => rw [diagAssemble_bdy _ _ _ l hs, diagAssemble_bdy _ _ _ l hs]
    | pos => rw [diagAssemble_pos _ _ _ l hs, diagAssemble_pos _ _ _ l hs]
    | neg => exact absurd hs hl
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  · rw [diagPlaqSide_01 _ rfl rfl] at hp
    have hv : v.val < N := by split_ifs at hp with h1; exact h1
    have hv1 : (v + 1).val = v.val + 1 := zmod_add_one_val_lt_of_lt hv
    dsimp only [diamondPlaqHolonomy]
    rw [hnotneg _ (by rw [diagLinkSide_0 _ rfl]; dsimp only; rw [if_pos hv]; decide),
      hnotneg _ (by rw [diagLinkSide_1 _ rfl]; change (if (v + 1).val = 0 ∨ (v + 1).val = N then DiagSide.bdy else if (v + 1).val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [hv1]; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_0 _ rfl]; change (if v.val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [if_pos hv]; decide),
      hnotneg _ (by rw [diagLinkSide_1 _ rfl]; split_ifs <;> decide)]
  · rw [diagPlaqSide_02 _ rfl rfl] at hp
    have hv : v.val < N := by split_ifs at hp with h1; exact h1
    have hv1 : (v + 1).val = v.val + 1 := zmod_add_one_val_lt_of_lt hv
    dsimp only [diamondPlaqHolonomy]
    rw [hnotneg _ (by rw [diagLinkSide_0 _ rfl]; dsimp only; rw [if_pos hv]; decide),
      hnotneg _ (by rw [diagLinkSide_2 _ rfl]; change (if (v + 1).val = 0 ∨ (v + 1).val = N then DiagSide.bdy else if (v + 1).val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [hv1]; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_0 _ rfl]; change (if v.val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [if_pos hv]; decide),
      hnotneg _ (by rw [diagLinkSide_2 _ rfl]; split_ifs <;> decide)]
  · rw [diagPlaqSide_03 _ rfl rfl] at hp; dsimp only at hp
    have hv : 1 ≤ v.val ∧ v.val < N := by split_ifs at hp with h1 h2; omega
    have hv1 : (v + 1).val = v.val + 1 := zmod_add_one_val_lt_of_lt hv.2
    have hvm : (v - 1).val = v.val - 1 := zmod_sub_one_val_of_pos hv.1
    dsimp only [diamondPlaqHolonomy]
    rw [hnotneg _ (by rw [diagLinkSide_0 _ rfl]; dsimp only; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_3 _ rfl]; change (if 1 ≤ (v + 1).val ∧ (v + 1).val ≤ N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [hv1]; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_0 _ rfl]; change (if (v - 1).val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [hvm]; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_3 _ rfl]; dsimp only; split_ifs <;> first | decide | omega)]
  · rw [diagPlaqSide_12 _ rfl rfl] at hp; dsimp only at hp
    have hv : 1 ≤ v.val ∧ v.val < N := by split_ifs at hp with h1 h2; omega
    dsimp only [diamondPlaqHolonomy]
    rw [hnotneg _ (by rw [diagLinkSide_1 _ rfl]; dsimp only; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_2 _ rfl]; change (if v.val = 0 ∨ v.val = N then DiagSide.bdy else if v.val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_1 _ rfl]; change (if v.val = 0 ∨ v.val = N then DiagSide.bdy else if v.val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_2 _ rfl]; dsimp only; split_ifs <;> first | decide | omega)]
  · rw [diagPlaqSide_13 _ rfl rfl] at hp; dsimp only at hp
    have hv : 1 ≤ v.val ∧ v.val ≤ N := by split_ifs at hp with h1; exact h1
    have hvm : (v - 1).val = v.val - 1 := zmod_sub_one_val_of_pos hv.1
    dsimp only [diamondPlaqHolonomy]
    rw [hnotneg _ (by rw [diagLinkSide_1 _ rfl]; dsimp only; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_3 _ rfl]; change (if 1 ≤ v.val ∧ v.val ≤ N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [if_pos hv]; decide),
      hnotneg _ (by rw [diagLinkSide_1 _ rfl]; change (if (v - 1).val = 0 ∨ (v - 1).val = N then DiagSide.bdy else if (v - 1).val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [hvm]; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_3 _ rfl]; dsimp only; rw [if_pos hv]; decide)]
  · rw [diagPlaqSide_23 _ rfl rfl] at hp; dsimp only at hp
    have hv : 1 ≤ v.val ∧ v.val ≤ N := by split_ifs at hp with h1; exact h1
    have hvm : (v - 1).val = v.val - 1 := zmod_sub_one_val_of_pos hv.1
    dsimp only [diamondPlaqHolonomy]
    rw [hnotneg _ (by rw [diagLinkSide_2 _ rfl]; dsimp only; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_3 _ rfl]; change (if 1 ≤ v.val ∧ v.val ≤ N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [if_pos hv]; decide),
      hnotneg _ (by rw [diagLinkSide_2 _ rfl]; change (if (v - 1).val = 0 ∨ (v - 1).val = N then DiagSide.bdy else if (v - 1).val < N then DiagSide.pos else DiagSide.neg) ≠ .neg; rw [hvm]; split_ifs <;> first | decide | omega),
      hnotneg _ (by rw [diagLinkSide_3 _ rfl]; dsimp only; rw [if_pos hv]; decide)]

/-- Straddling plaquette type: `(x, (0, 3))` with `v = 0` or `v = N`. -/
abbrev StradPlaq (M N L1 L2 : ℕ) :=
  { p : DiamondPlaq M N L1 L2 // diagPlaqSide p = .strad }

/-- Positive half-path `W_+(ωp)` of a straddling `(0, 3)` plaquette on `v ∈ {0, N}`,
using ONLY `pos` links (zero cut links, zero half-link splitting!). -/
def stradHalfMatrix {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (p : StradPlaq M N L1 L2) (ωp : PosConfig M N L1 L2) : SU2 :=
  let x := p.1.1
  if hv0 : x.1.1.2.val = 0 then
    ωp ⟨(x, (0 : Fin 4)), by
        have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        rw [diagLinkSide_0 _ rfl, if_pos (by omega)]⟩ *
      ωp ⟨(stepSite x 0, (3 : Fin 4)), by
        have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        have h1 : (x.1.1.2 + 1).val = 1 := by
          rw [zmod_add_one_val_lt_of_lt (by omega : x.1.1.2.val < N)]; omega
        rw [diagLinkSide_3 _ rfl]
        change (if 1 ≤ (x.1.1.2 + 1).val ∧ (x.1.1.2 + 1).val ≤ N then DiagSide.pos else DiagSide.neg) = .pos
        rw [h1]; split_ifs <;> first | rfl | omega⟩
  else
    have hvN : x.1.1.2.val = N := by
      have hp : diagPlaqSide p.1 = .strad := p.2
      rcases hx : p.1 with ⟨⟨⟨⟨u, vv⟩, hpar⟩, ⟨x1, x2⟩⟩, ⟨⟨μ, ν⟩, hμν⟩⟩
      rw [hx] at hp
      dsimp only [x] at hv0 ⊢
      rw [hx] at hv0 ⊢
      dsimp only at hv0 ⊢
      fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
      · rw [diagPlaqSide_01 _ rfl rfl] at hp; split_ifs at hp
      · rw [diagPlaqSide_02 _ rfl rfl] at hp; split_ifs at hp
      · rw [diagPlaqSide_03 _ rfl rfl] at hp; dsimp only at hp
        have h0 : vv.val = 0 ∨ vv.val = N := by split_ifs at hp with h1; exact h1
        exact h0.resolve_left hv0
      · rw [diagPlaqSide_12 _ rfl rfl] at hp; split_ifs at hp
      · rw [diagPlaqSide_13 _ rfl rfl] at hp; split_ifs at hp
      · rw [diagPlaqSide_23 _ rfl rfl] at hp; split_ifs at hp
    ωp ⟨(x, (3 : Fin 4)), by
        have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        rw [diagLinkSide_3 _ rfl, if_pos (by omega)]⟩ *
      ωp ⟨(stepSite x 3, (0 : Fin 4)), by
        have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        have hm : (x.1.1.2 - 1).val = N - 1 := by
          rw [zmod_sub_one_val_of_pos (by omega : 1 ≤ x.1.1.2.val)]; omega
        rw [diagLinkSide_0 _ rfl]
        change (if (x.1.1.2 - 1).val < N then DiagSide.pos else DiagSide.neg) = .pos
        rw [hm]; split_ifs <;> first | rfl | omega⟩

/-- Exact straddling plaquette factorization on `H_0 ∪ H_N`:
`SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ωp ωm) p) = ∑ c : Fin 4, toVec4 (W_+ ωp) c * toVec4 (W_+ ωm) c`. -/
lemma halfTr_stradPlaq_eq_sum {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (p : StradPlaq M N L1 L2) (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2) :
    SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ωp ωm) p.1) =
      ∑ c : Fin 4, SU2.toVec4 (stradHalfMatrix p ωp) c * SU2.toVec4 (stradHalfMatrix p ωm) c := by
  rw [← SU2.halfTr_mul_inv_eq_sum]
  rcases p with ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, hp⟩
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2N : 0 < 2 * N := Nat.mul_pos (by decide) hN
  haveI : NeZero (2 * N) := ⟨h2N.ne'⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  · rw [diagPlaqSide_01 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_02 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_03 _ rfl rfl] at hp
    have hv : x.1.1.2.val = 0 ∨ x.1.1.2.val = N := by
      split_ifs at hp with h1; exact h1
    have hrefl_x : diagReflSite x = x := by
      rcases x with ⟨⟨⟨u, v⟩, hpar⟩, ⟨x1, x2⟩⟩
      apply Prod.ext
      · apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp [diagReflSite]
          apply ZMod.val_injective (2 * N)
          rcases hv with h0 | hNv
          · rw [(zmod_neg_val_eq v).1 h0, h0]
          · rw [(zmod_neg_val_eq v).2.1 hNv, hNv]
      · rfl
    rcases hv with hv0 | hvN
    · have hl1 : diagLinkSide (x, (0 : Fin 4)) = .pos := by
        rw [diagLinkSide_0 _ rfl, if_pos (by omega)]
      have hl2 : diagLinkSide (stepSite x 0, (3 : Fin 4)) = .pos := by
        have h1 : (x.1.1.2 + 1).val = 1 := by
          rw [zmod_add_one_val_lt_of_lt (by omega : x.1.1.2.val < N), hv0]
        rw [diagLinkSide_3 _ rfl]
        change (if 1 ≤ (x.1.1.2 + 1).val ∧ (x.1.1.2 + 1).val ≤ N then DiagSide.pos else DiagSide.neg) = .pos
        rw [h1]; split_ifs <;> first | rfl | omega
      have hl4 : diagLinkSide (x, (3 : Fin 4)) = .neg := by
        rw [diagLinkSide_3 _ rfl, if_neg (by omega)]
      have hl3 : diagLinkSide (stepSite x 3, (0 : Fin 4)) = .neg := by
        have h3 : diagReflLink (stepSite x 0, (3 : Fin 4)) = (stepSite x 3, (0 : Fin 4)) := by
          simp [diagReflLink, diagReflSite_stepSite, hrefl_x, swap03_0, swap03_3]
        rw [← h3]
        exact diagLinkSide_diagReflLink_of_pos hl2
      have hθ4 : diagReflLink (x, (3 : Fin 4)) = (x, (0 : Fin 4)) := by
        simp [diagReflLink, hrefl_x, swap03_3]
      have hθ3 : diagReflLink (stepSite x 3, (0 : Fin 4)) = (stepSite x 0, (3 : Fin 4)) := by
        simp [diagReflLink, diagReflSite_stepSite, hrefl_x, swap03_0, swap03_3]
      dsimp only [diamondPlaqHolonomy, stradHalfMatrix]
      rw [dif_pos hv0, dif_pos hv0]
      have ha1 : diagAssemble ωb ωp ωm (x, (0 : Fin 4)) = ωp ⟨_, hl1⟩ := diagAssemble_pos _ _ _ _ hl1
      have ha2 : diagAssemble ωb ωp ωm (stepSite x 0, (3 : Fin 4)) = ωp ⟨_, hl2⟩ :=
        diagAssemble_pos _ _ _ _ hl2
      have ha4 : diagAssemble ωb ωp ωm (x, (3 : Fin 4)) = ωm ⟨_, hl1⟩ := by
        rw [diagAssemble_neg _ _ _ _ hl4]; congr 1; exact Subtype.ext hθ4
      have ha3 : diagAssemble ωb ωp ωm (stepSite x 3, (0 : Fin 4)) = ωm ⟨_, hl2⟩ := by
        rw [diagAssemble_neg _ _ _ _ hl3]; congr 1; exact Subtype.ext hθ3
      change SU2.halfTr (diagAssemble ωb ωp ωm (x, (0 : Fin 4)) *
        diagAssemble ωb ωp ωm (stepSite x (0 : Fin 4), (3 : Fin 4)) *
        (diagAssemble ωb ωp ωm (stepSite x (3 : Fin 4), (0 : Fin 4)))⁻¹ *
        (diagAssemble ωb ωp ωm (x, (3 : Fin 4)))⁻¹) = _
      rw [ha1, ha2, ha3, ha4]
      congr 1
      simp [mul_assoc]
    · have hne0 : x.1.1.2.val ≠ 0 := by omega
      have hl4 : diagLinkSide (x, (3 : Fin 4)) = .pos := by
        rw [diagLinkSide_3 _ rfl, if_pos (by omega)]
      have hl3 : diagLinkSide (stepSite x 3, (0 : Fin 4)) = .pos := by
        have hm : (x.1.1.2 - 1).val = N - 1 := by
          rw [zmod_sub_one_val_of_pos (by omega : 1 ≤ x.1.1.2.val), hvN]
        rw [diagLinkSide_0 _ rfl]
        change (if (x.1.1.2 - 1).val < N then DiagSide.pos else DiagSide.neg) = .pos
        rw [hm]; split_ifs <;> first | rfl | omega
      have hl1 : diagLinkSide (x, (0 : Fin 4)) = .neg := by
        rw [diagLinkSide_0 _ rfl, if_neg (by omega)]
      have hl2 : diagLinkSide (stepSite x 0, (3 : Fin 4)) = .neg := by
        have h2 : diagReflLink (stepSite x 3, (0 : Fin 4)) = (stepSite x 0, (3 : Fin 4)) := by
          simp [diagReflLink, diagReflSite_stepSite, hrefl_x, swap03_0, swap03_3]
        rw [← h2]
        exact diagLinkSide_diagReflLink_of_pos hl3
      have hθ1 : diagReflLink (x, (0 : Fin 4)) = (x, (3 : Fin 4)) := by
        simp [diagReflLink, hrefl_x, swap03_0]
      have hθ2 : diagReflLink (stepSite x 0, (3 : Fin 4)) = (stepSite x 3, (0 : Fin 4)) := by
        simp [diagReflLink, diagReflSite_stepSite, hrefl_x, swap03_0, swap03_3]
      dsimp only [diamondPlaqHolonomy, stradHalfMatrix]
      rw [dif_neg hne0, dif_neg hne0]
      have ha4 : diagAssemble ωb ωp ωm (x, (3 : Fin 4)) = ωp ⟨_, hl4⟩ := diagAssemble_pos _ _ _ _ hl4
      have ha3 : diagAssemble ωb ωp ωm (stepSite x 3, (0 : Fin 4)) = ωp ⟨_, hl3⟩ :=
        diagAssemble_pos _ _ _ _ hl3
      have ha1 : diagAssemble ωb ωp ωm (x, (0 : Fin 4)) = ωm ⟨_, hl4⟩ := by
        rw [diagAssemble_neg _ _ _ _ hl1]; congr 1; exact Subtype.ext hθ1
      have ha2 : diagAssemble ωb ωp ωm (stepSite x 0, (3 : Fin 4)) = ωm ⟨_, hl3⟩ := by
        rw [diagAssemble_neg _ _ _ _ hl2]; congr 1; exact Subtype.ext hθ2
      change SU2.halfTr (diagAssemble ωb ωp ωm (x, (0 : Fin 4)) *
        diagAssemble ωb ωp ωm (stepSite x (0 : Fin 4), (3 : Fin 4)) *
        (diagAssemble ωb ωp ωm (stepSite x (3 : Fin 4), (0 : Fin 4)))⁻¹ *
        (diagAssemble ωb ωp ωm (x, (3 : Fin 4)))⁻¹) = _
      rw [ha1, ha2, ha3, ha4, ← SU24DTorusReflectionPositivityAndLargeField.SU2.halfTr_inv]
      congr 1
      simp [mul_assoc]
  · rw [diagPlaqSide_12 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_13 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_23 _ rfl rfl] at hp; split_ifs at hp

/-! ### 5. Wilson Action, Partition Function, and Unconditional Diagonal Hyperplane RP -/

/-- Plaquette-weighted 4D `SU(2)` Wilson Boltzmann weight on the diamond torus
with arbitrary plaquette sign assignment `ε : DiamondPlaq → ℝ`. -/
def diamondWilsonWeight {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]
    (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ) (U : DiamondConfig M N L1 L2) : ℝ :=
  Real.exp (β * ∑ p : DiamondPlaq M N L1 L2, ε p * SU2.halfTr (diamondPlaqHolonomy U p))

/-- Partition function `Z(β, ε) = ∫ U, diamondWilsonWeight β ε U ∂dProdHaar`. -/
def diamondWilsonZ {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]
    (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ) : ℝ :=
  ∫ U, diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)

/-- Normalized Wilson expectation `⟨F⟩_{β, ε}`. -/
def diamondWilsonExpect {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]
    (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ) (F : DiamondConfig M N L1 L2 → ℝ) : ℝ :=
  (∫ U, F U * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) /
    diamondWilsonZ β ε

private lemma measurable_diamondPlaqHolonomy {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (p : DiamondPlaq M N L1 L2) :
    Measurable (fun U : DiamondConfig M N L1 L2 => diamondPlaqHolonomy U p) := by
  unfold diamondPlaqHolonomy
  have h1 : Measurable (fun U : DiamondConfig M N L1 L2 => U (p.1, p.2.1.1)) := measurable_pi_apply _
  have h2 : Measurable (fun U : DiamondConfig M N L1 L2 => U (stepSite p.1 p.2.1.1, p.2.1.2)) :=
    measurable_pi_apply _
  have h3 : Measurable (fun U : DiamondConfig M N L1 L2 => (U (stepSite p.1 p.2.1.2, p.2.1.1))⁻¹) :=
    continuous_inv.measurable.comp (measurable_pi_apply _)
  have h4 : Measurable (fun U : DiamondConfig M N L1 L2 => (U (p.1, p.2.1.2))⁻¹) :=
    continuous_inv.measurable.comp (measurable_pi_apply _)
  exact continuous_mul.measurable.comp
    ((continuous_mul.measurable.comp ((continuous_mul.measurable.comp (h1.prodMk h2)).prodMk h3)).prodMk h4)

private lemma measurable_halfTr_diamondPlaqHolonomy {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (p : DiamondPlaq M N L1 L2) :
    Measurable (fun U : DiamondConfig M N L1 L2 => SU2.halfTr (diamondPlaqHolonomy U p)) :=
  SU2.measurable_halfTr.comp (measurable_diamondPlaqHolonomy p)

private lemma diamondWilsonWeight_bounded {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    [NeZero L1] [NeZero L2] (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ ∀ U, c ≤ diamondWilsonWeight β ε U ∧ diamondWilsonWeight β ε U ≤ C := by
  let B : ℝ := |β| * ∑ p : DiamondPlaq M N L1 L2, |ε p|
  refine ⟨Real.exp (-B), Real.exp B, Real.exp_pos _, fun U => ?_⟩
  have habs : |β * ∑ p : DiamondPlaq M N L1 L2, ε p * SU2.halfTr (diamondPlaqHolonomy U p)| ≤ B := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
    calc |∑ p, ε p * SU2.halfTr (diamondPlaqHolonomy U p)|
        ≤ ∑ p, |ε p * SU2.halfTr (diamondPlaqHolonomy U p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, |ε p| := Finset.sum_le_sum fun p _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (SU2.abs_halfTr_le_one _)
  have hb := abs_le.mp habs
  exact ⟨Real.exp_le_exp.mpr hb.1, Real.exp_le_exp.mpr hb.2⟩

private lemma measurable_diamondWilsonWeight {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    [NeZero L1] [NeZero L2] (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ) :
    Measurable (diamondWilsonWeight β ε) := by
  unfold diamondWilsonWeight
  exact Real.continuous_exp.measurable.comp
    (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
      measurable_const.mul (measurable_halfTr_diamondPlaqHolonomy p)))

lemma diamondWilsonZ_pos {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]
    (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ) :
    0 < diamondWilsonZ β ε := by
  obtain ⟨c, C, hc, hU⟩ := diamondWilsonWeight_bounded β ε
  have hi : Integrable (diamondWilsonWeight β ε) (dProdHaar (DiamondLink M N L1 L2)) :=
    Integrable.of_bound (measurable_diamondWilsonWeight β ε).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hc (hU U).1)]
        exact (hU U).2)
  have hle : (∫ _U, c ∂dProdHaar (DiamondLink M N L1 L2)) ≤ diamondWilsonZ β ε :=
    integral_mono (integrable_const c) hi (fun U => (hU U).1)
  rw [integral_const, probReal_univ, one_smul] at hle
  exact lt_of_lt_of_le hc hle

private lemma measurable_stradHalfMatrix {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    (p : StradPlaq M N L1 L2) :
    Measurable (stradHalfMatrix p) := by
  have hmul : Measurable (fun q : SU2 × SU2 => q.1 * q.2) := continuous_mul.measurable
  change Measurable (fun ωp : PosConfig M N L1 L2 => stradHalfMatrix p ωp)
  unfold stradHalfMatrix
  dsimp only
  split_ifs
  · exact hmul.comp ((measurable_pi_apply (X := fun _ : PosLink M N L1 L2 => SU2) _).prodMk
      (measurable_pi_apply (X := fun _ : PosLink M N L1 L2 => SU2) _))
  · exact hmul.comp ((measurable_pi_apply (X := fun _ : PosLink M N L1 L2 => SU2) _).prodMk
      (measurable_pi_apply (X := fun _ : PosLink M N L1 L2 => SU2) _))

private lemma abs_toVec4_le_one_local (u : SU2) (c : Fin 4) : |SU2.toVec4 u c| ≤ 1 := by
  have h1 := u.norm_sq
  fin_cases c <;>
    (dsimp [SU2.toVec4]
     exact abs_le.mpr ⟨by nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3],
       by nlinarith [sq_nonneg u.a0, sq_nonneg u.a1, sq_nonneg u.a2, sq_nonneg u.a3]⟩)

private lemma diamondWilsonWeight_factorize {M N L1 L2 : ℕ} [NeZero M] [NeZero N]
    [NeZero L1] [NeZero L2] (β : ℝ) (ε : DiamondPlaq M N L1 L2 → ℝ)
    (hε_refl : ∀ p, ε (diagReflPlaq p) = ε p)
    (hε_strad : ∀ p, diagPlaqSide p = .strad → ε p = 1)
    (ωb : BdyConfig M N L1 L2) (ωp ωm : PosConfig M N L1 L2) :
    let S_bdy : ℝ := β * ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .bdy),
      ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb (fun _ => 1) (fun _ => 1)) p)
    let S_pos (ω : PosConfig M N L1 L2) : ℝ :=
      -(β * ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .pos),
        ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ω (fun _ => 1)) p))
    let A (i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4))) (ω : PosConfig M N L1 L2) : ℝ :=
      let pc := (Fintype.equivFin (StradPlaq M N L1 L2 × Fin 4)).symm i
      SU2.toVec4 (stradHalfMatrix pc.1 ω) pc.2
    diamondWilsonWeight β ε (diagAssemble ωb ωp ωm) =
      Real.exp S_bdy * Real.exp (-S_pos ωp - S_pos ωm) *
        Real.exp (∑ i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)), β * (A i ωp * A i ωm)) := by
  intro S_bdy S_pos A
  unfold diamondWilsonWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  let f (p : DiamondPlaq M N L1 L2) : ℝ :=
    ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ωp ωm) p)
  have hpart : (∑ p : DiamondPlaq M N L1 L2, f p) =
      (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .bdy), f p) +
      (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .pos), f p) +
      (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .neg), f p) +
      (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .strad), f p) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .bdy))
        (Finset.univ.filter (fun p => diagPlaqSide p = .pos)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .bdy) ∪
          Finset.univ.filter (fun p => diagPlaqSide p = .pos))
        (Finset.univ.filter (fun p => diagPlaqSide p = .neg)) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [mem_union, mem_filter, mem_univ, true_and] at hp1 hp2
        rcases hp1 with h | h <;> (rw [h] at hp2; cases hp2)
    have hdisj3 : Disjoint
        ((Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .bdy) ∪
          Finset.univ.filter (fun p => diagPlaqSide p = .pos)) ∪
          Finset.univ.filter (fun p => diagPlaqSide p = .neg))
        (Finset.univ.filter (fun p => diagPlaqSide p = .strad)) :=
      Finset.disjoint_left.mpr fun p hp1 hp2 => by
        simp only [mem_union, mem_filter, mem_univ, true_and] at hp1 hp2
        rcases hp1 with (h | h) | h <;> (rw [h] at hp2; cases hp2)
    have hunion :
        ((Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .bdy) ∪
          Finset.univ.filter (fun p => diagPlaqSide p = .pos)) ∪
          Finset.univ.filter (fun p => diagPlaqSide p = .neg)) ∪
          Finset.univ.filter (fun p => diagPlaqSide p = .strad) = Finset.univ := by
      ext p; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      cases diagPlaqSide p <;> simp
    conv_lhs => rw [← hunion]
    rw [sum_union hdisj3, sum_union hdisj2, sum_union hdisj1]
  have hbdy : (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .bdy), f p) =
      ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .bdy),
        ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb (fun _ => 1) (fun _ => 1)) p) :=
    Finset.sum_congr rfl fun p hp => by
      dsimp only [f]
      rw [diamondPlaqHolonomy_bdy_indep (mem_filter.mp hp).2 ωb ωp ωm (fun _ => 1) (fun _ => 1)]
  have hpos : (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .pos), f p) =
      ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .pos),
        ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ωp (fun _ => 1)) p) :=
    Finset.sum_congr rfl fun p hp => by
      dsimp only [f]
      rw [diamondPlaqHolonomy_pos_indep (mem_filter.mp hp).2 ωb ωp ωm (fun _ => 1)]
  have hneg : (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .neg), f p) =
      ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .pos),
        ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ωm (fun _ => 1)) p) := by
    refine Finset.sum_nbij diagReflPlaq ?_ ?_ ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨mem_univ _, diagPlaqSide_diagReflPlaq_of_neg (mem_filter.mp hp).2⟩
    · intro p1 _ p2 _ heq
      have := congrArg diagReflPlaq heq
      simpa [diagReflPlaq_invol] using this
    · intro q hq
      refine ⟨diagReflPlaq q,
        mem_filter.mpr ⟨mem_univ _, diagPlaqSide_diagReflPlaq_of_pos (mem_filter.mp hq).2⟩,
        diagReflPlaq_invol q⟩
    · intro p hp
      dsimp only [f]
      have hU : diagAssemble ωb ωp ωm = diagReflConfig (diagAssemble ωb ωm ωp) :=
        (diagReflConfig_diagAssemble ωb ωm ωp).symm
      rw [← hε_refl p, hU, halfTr_diamondPlaqHolonomy_diagRefl,
        diamondPlaqHolonomy_pos_indep (diagPlaqSide_diagReflPlaq_of_neg (mem_filter.mp hp).2)
          ωb ωm ωp (fun _ => 1)]
  have hstrad : β * (∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .strad), f p) =
      ∑ i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)), β * (A i ωp * A i ωm) := by
    rw [Finset.mul_sum]
    have hsub : (∑ p ∈ Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .strad),
          β * f p) =
        ∑ p : StradPlaq M N L1 L2,
          β * (∑ c : Fin 4, SU2.toVec4 (stradHalfMatrix p ωp) c * SU2.toVec4 (stradHalfMatrix p ωm) c) := by
      have hst : (∑ p : StradPlaq M N L1 L2, β * f p.1) =
          ∑ p ∈ Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .strad), β * f p :=
        (Finset.sum_subtype (Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .strad))
          (fun p => by simp only [mem_filter, mem_univ, true_and]) (fun p => β * f p)).symm
      rw [← hst]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [f]
      rw [hε_strad p.1 p.2, one_mul, halfTr_stradPlaq_eq_sum p ωb ωp ωm]
    rw [hsub]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fintype.equivFin (StradPlaq M N L1 L2 × Fin 4)) _ _ fun pc => by
      dsimp only [A]
      rw [Equiv.symm_apply_apply])
  rw [hpart, hbdy, hpos, hneg]
  dsimp only [S_bdy, S_pos]
  linarith [hstrad]

/-- **Unconditional Diagonal Hyperplane Reflection Positivity ($\Theta_{03}$, $x_0 = x_3$)
on the 4D `SU(2)` Diamond Torus:**
for all $M, N, L_1, L_2 \ge 1$, all $\beta \ge 0$, any $\Theta_{03}$-invariant plaquette sign
assignment $\varepsilon$ (`+1` on straddling $(0, 3)$ plaquettes), and every bounded measurable
observable $F$ depending only on `bdy ∪ pos` links:
`0 ≤ diamondWilsonExpect β ε (fun U => F U * F (diagReflConfig U))`. -/
theorem diamondTorus_diagonal_rp {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]
    {β : ℝ} (hβ : 0 ≤ β) (ε : DiamondPlaq M N L1 L2 → ℝ)
    (hε_refl : ∀ p, ε (diagReflPlaq p) = ε p)
    (hε_strad : ∀ p, diagPlaqSide p = .strad → ε p = 1)
    (F : DiamondConfig M N L1 L2 → ℝ)
    (hF_meas : Measurable F)
    (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ ωb ωp ωm ωm', F (diagAssemble ωb ωp ωm) = F (diagAssemble ωb ωp ωm')) :
    0 ≤ diamondWilsonExpect β ε (fun U => F U * F (diagReflConfig U)) := by
  unfold diamondWilsonExpect
  refine div_nonneg ?_ (diamondWilsonZ_pos β ε).le
  have hmp := measurePreserving_diagAssemble M N L1 L2
  have hmeas_int : Measurable (fun U : DiamondConfig M N L1 L2 =>
      F U * F (diagReflConfig U) * diamondWilsonWeight β ε U) := by
    have hR : Measurable (diagReflConfig (M := M) (N := N) (L1 := L1) (L2 := L2)) :=
      measurable_pi_lambda _ fun l => measurable_pi_apply (diagReflLink l)
    exact (hF_meas.mul (hF_meas.comp hR)).mul (measurable_diamondWilsonWeight β ε)
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_int.aestronglyMeasurable]
  obtain ⟨CF, hCF⟩ := hF_bdd
  obtain ⟨_, CW, _, hCW⟩ := diamondWilsonWeight_bounded β ε
  have hint_prod : Integrable
      (fun p : BdyConfig M N L1 L2 × (PosConfig M N L1 L2 × PosConfig M N L1 L2) =>
        F (diagAssemble p.1 p.2.1 p.2.2) *
          F (diagReflConfig (diagAssemble p.1 p.2.1 p.2.2)) *
          diamondWilsonWeight β ε (diagAssemble p.1 p.2.1 p.2.2))
      ((dProdHaar (BdyLink M N L1 L2)).prod
        ((dProdHaar (PosLink M N L1 L2)).prod (dProdHaar (PosLink M N L1 L2)))) := by
    refine Integrable.of_bound (hmeas_int.comp hmp.measurable).aestronglyMeasurable
      (CF * CF * max CW 0) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hCF (diagAssemble p.1 p.2.1 p.2.2)
    have h2 := hCF (diagReflConfig (diagAssemble p.1 p.2.1 p.2.2))
    have h3 : |diamondWilsonWeight β ε (diagAssemble p.1 p.2.1 p.2.2)| ≤ max CW 0 := by
      have hpos : 0 < diamondWilsonWeight β ε (diagAssemble p.1 p.2.1 p.2.2) := Real.exp_pos _
      rw [abs_of_pos hpos]
      exact (hCW _).2.trans (le_max_left _ _)
    have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) h1
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCF0) h3 (abs_nonneg _) (mul_nonneg hCF0 hCF0)
  rw [MeasureTheory.integral_prod _ hint_prod]
  refine integral_nonneg fun ωb => ?_
  have hint_inner : Integrable
      (fun q : PosConfig M N L1 L2 × PosConfig M N L1 L2 =>
        F (diagAssemble ωb q.1 q.2) *
          F (diagReflConfig (diagAssemble ωb q.1 q.2)) *
          diamondWilsonWeight β ε (diagAssemble ωb q.1 q.2))
      ((dProdHaar (PosLink M N L1 L2)).prod (dProdHaar (PosLink M N L1 L2))) := by
    have hmeas_q : Measurable (fun q : PosConfig M N L1 L2 × PosConfig M N L1 L2 =>
        diagAssemble ωb q.1 q.2) :=
      hmp.measurable.comp (measurable_const.prodMk measurable_id)
    refine Integrable.of_bound (hmeas_int.comp hmeas_q).aestronglyMeasurable
      (CF * CF * max CW 0) (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hCF (diagAssemble ωb q.1 q.2)
    have h2 := hCF (diagReflConfig (diagAssemble ωb q.1 q.2))
    have h3 : |diamondWilsonWeight β ε (diagAssemble ωb q.1 q.2)| ≤ max CW 0 := by
      have hpos : 0 < diamondWilsonWeight β ε (diagAssemble ωb q.1 q.2) := Real.exp_pos _
      rw [abs_of_pos hpos]
      exact (hCW _).2.trans (le_max_left _ _)
    have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) h1
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCF0) h3 (abs_nonneg _) (mul_nonneg hCF0 hCF0)
  rw [MeasureTheory.integral_prod _ hint_inner]
  let S_bdy : ℝ := β * ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .bdy),
    ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb (fun _ => 1) (fun _ => 1)) p)
  have hmeas_pos : Measurable (fun ω : PosConfig M N L1 L2 => diagAssemble ωb ω (fun _ => 1)) := by
    refine measurable_pi_lambda _ fun l => ?_
    unfold diagAssemble
    split
    · exact measurable_const
    · exact measurable_pi_apply _
    · exact measurable_const
  let S_plus : BoundedMeasurableObs (PosConfig M N L1 L2) :=
    { toFun := fun ω =>
        -(β * ∑ p ∈ Finset.univ.filter (fun p => diagPlaqSide p = .pos),
          ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ω (fun _ => 1)) p))
      measurable' :=
        (measurable_const.mul (Finset.measurable_sum _ fun p _ =>
          measurable_const.mul ((measurable_halfTr_diamondPlaqHolonomy p).comp hmeas_pos))).neg
      bounded' := by
        refine ⟨|β| * ∑ p ∈ Finset.univ.filter (fun p : DiamondPlaq M N L1 L2 => diagPlaqSide p = .pos),
          |ε p|, fun ω => ?_⟩
        rw [abs_neg, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
        calc |∑ p ∈ _, ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ω (fun _ => 1)) p)|
            ≤ ∑ p ∈ _, |ε p * SU2.halfTr (diamondPlaqHolonomy (diagAssemble ωb ω (fun _ => 1)) p)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p ∈ _, |ε p| := Finset.sum_le_sum fun p _ => by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (SU2.abs_halfTr_le_one _) }
  let A : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)) →
      BoundedMeasurableObs (PosConfig M N L1 L2) := fun i =>
    let pc := (Fintype.equivFin (StradPlaq M N L1 L2 × Fin 4)).symm i
    { toFun := fun ω => SU2.toVec4 (stradHalfMatrix pc.1 ω) pc.2
      measurable' := ((measurable_pi_apply pc.2).comp SU2.measurable_toVec4).comp
        (measurable_stradHalfMatrix pc.1)
      bounded' := ⟨1, fun ω => abs_toVec4_le_one_local _ _⟩ }
  let f : BoundedMeasurableObs (PosConfig M N L1 L2) :=
    { toFun := fun ω => F (diagAssemble ωb ω (fun _ => 1))
      measurable' := hF_meas.comp hmeas_pos
      bounded' := ⟨CF, fun ω => hCF _⟩ }
  have hrew (ωp : PosConfig M N L1 L2) :
      (∫ ωm, F (diagAssemble ωb ωp ωm) * F (diagReflConfig (diagAssemble ωb ωp ωm)) *
          diamondWilsonWeight β ε (diagAssemble ωb ωp ωm) ∂dProdHaar (PosLink M N L1 L2)) =
        Real.exp S_bdy *
          ∫ ωm, f ωp * f ωm *
            boltzmannKernel S_plus (fun _ => β) (fun i => A i) ωp ωm ∂dProdHaar (PosLink M N L1 L2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ωm => ?_)
    dsimp only
    rw [diagReflConfig_diagAssemble,
      hF_dep ωb ωp ωm (fun _ => 1),
      hF_dep ωb ωm ωp (fun _ => 1),
      diamondWilsonWeight_factorize β ε hε_refl hε_strad ωb ωp ωm]
    dsimp only [f, S_bdy, S_plus, A, boltzmannKernel, crossCouplingKernel]
    change F (diagAssemble ωb ωp (fun _ => 1)) * F (diagAssemble ωb ωm (fun _ => 1)) *
      (Real.exp S_bdy * Real.exp (-S_plus.toFun ωp - S_plus.toFun ωm) *
        Real.exp (∑ i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)),
          β * ((A i).toFun ωp * (A i).toFun ωm))) =
      Real.exp S_bdy *
        (F (diagAssemble ωb ωp (fun _ => 1)) * F (diagAssemble ωb ωm (fun _ => 1)) *
          Real.exp (-S_plus.toFun ωp - S_plus.toFun ωm +
            ∑ i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)),
              β * (A i).toFun ωp * (A i).toFun ωm))
    rw [Real.exp_add]
    have hsum : (∑ i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)),
          β * ((A i).toFun ωp * (A i).toFun ωm)) =
        ∑ i : Fin (Fintype.card (StradPlaq M N L1 L2 × Fin 4)),
          β * (A i).toFun ωp * (A i).toFun ωm :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    ring
  simp_rw [hrew]
  rw [integral_const_mul]
  refine mul_nonneg (Real.exp_pos _).le ?_
  exact osterwalder_seiler_boltzmann_reflection_positive (dProdHaar (PosLink M N L1 L2))
    S_plus (fun _ => β) (fun _ => hβ) A f

/-- **Exact Diagonal Hyperplane Reflection Cauchy–Schwarz on the 4D `SU(2)` Diamond Torus:**
`(⟨F * Θ_{03} G⟩)^2 ≤ ⟨F * Θ_{03} F⟩ * ⟨G * Θ_{03} G⟩` for all bounded measurable
`Λ_+`-supported observables `F, G`. -/
theorem diamondTorus_diagonal_rp_cs {M N L1 L2 : ℕ} [NeZero M] [NeZero N] [NeZero L1] [NeZero L2]
    {β : ℝ} (hβ : 0 ≤ β) (ε : DiamondPlaq M N L1 L2 → ℝ)
    (hε_refl : ∀ p, ε (diagReflPlaq p) = ε p)
    (hε_strad : ∀ p, diagPlaqSide p = .strad → ε p = 1)
    (F G : DiamondConfig M N L1 L2 → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ ωb ωp ωm ωm', F (diagAssemble ωb ωp ωm) = F (diagAssemble ωb ωp ωm'))
    (hG_meas : Measurable G) (hG_bdd : ∃ C : ℝ, ∀ U, |G U| ≤ C)
    (hG_dep : ∀ ωb ωp ωm ωm', G (diagAssemble ωb ωp ωm) = G (diagAssemble ωb ωp ωm')) :
    diamondWilsonExpect β ε (fun U => F U * G (diagReflConfig U)) ^ 2 ≤
      diamondWilsonExpect β ε (fun U => F U * F (diagReflConfig U)) *
        diamondWilsonExpect β ε (fun U => G U * G (diagReflConfig U)) := by
  let a := diamondWilsonExpect β ε (fun U => F U * F (diagReflConfig U))
  let b := diamondWilsonExpect β ε (fun U => G U * G (diagReflConfig U))
  let c := diamondWilsonExpect β ε (fun U => F U * G (diagReflConfig U))
  have ha : 0 ≤ a := diamondTorus_diagonal_rp hβ ε hε_refl hε_strad F hF_meas hF_bdd hF_dep
  have hR_meas : Measurable (diagReflConfig (M := M) (N := N) (L1 := L1) (L2 := L2)) :=
    measurable_pi_lambda _ fun l => measurable_pi_apply (diagReflLink l)
  have hsym : diamondWilsonExpect β ε (fun U => G U * F (diagReflConfig U)) = c := by
    unfold c diamondWilsonExpect
    congr 1
    have hR_mp : MeasurePreserving (diagReflConfig (M := M) (N := N) (L1 := L1) (L2 := L2))
        (dProdHaar (DiamondLink M N L1 L2)) (dProdHaar (DiamondLink M N L1 L2)) := by
      let eL : DiamondLink M N L1 L2 ≃ DiamondLink M N L1 L2 :=
        { toFun := diagReflLink, invFun := diagReflLink,
          left_inv := diagReflLink_invol, right_inv := diagReflLink_invol }
      have h0 := measurePreserving_piCongrLeft (fun _ : DiamondLink M N L1 L2 => su2Haar) eL
      unfold dProdHaar
      convert h0 using 1
      funext U l
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, eL, diagReflConfig]
    have hW_inv (U : DiamondConfig M N L1 L2) :
        diamondWilsonWeight β ε (diagReflConfig U) = diamondWilsonWeight β ε U := by
      unfold diamondWilsonWeight
      congr 2
      refine Finset.sum_nbij diagReflPlaq (fun _ _ => mem_univ _)
        (fun p1 _ p2 _ heq => by simpa [diagReflPlaq_invol] using congrArg diagReflPlaq heq)
        (fun q _ => ⟨diagReflPlaq q, mem_univ _, diagReflPlaq_invol q⟩)
        (fun p _ => by rw [halfTr_diamondPlaqHolonomy_diagRefl, hε_refl p])
    have hFG_meas : Measurable (fun U => F U * G (diagReflConfig U) * diamondWilsonWeight β ε U) :=
      (hF_meas.mul (hG_meas.comp hR_meas)).mul (measurable_diamondWilsonWeight β ε)
    have heq := integral_map (μ := dProdHaar (DiamondLink M N L1 L2))
      hR_mp.measurable.aemeasurable hFG_meas.aestronglyMeasurable
    rw [hR_mp.map_eq] at heq
    rw [heq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only
    rw [diagReflConfig_invol, hW_inv]
    ring
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * a + 2 * t * c + b := by
    let H : DiamondConfig M N L1 L2 → ℝ := fun U => t * F U + G U
    obtain ⟨CF, hCF⟩ := hF_bdd
    obtain ⟨CG, hCG⟩ := hG_bdd
    have hH_meas : Measurable H := (measurable_const.mul hF_meas).add hG_meas
    have hH_bdd : ∃ C, ∀ U, |H U| ≤ C := ⟨|t| * CF + CG, fun U => by
      calc |t * F U + G U| ≤ |t * F U| + |G U| := abs_add_le _ _
        _ = |t| * |F U| + |G U| := by rw [abs_mul]
        _ ≤ |t| * CF + CG := add_le_add (mul_le_mul_of_nonneg_left (hCF U) (abs_nonneg t)) (hCG U)⟩
    have hH_dep : ∀ ωb ωp ωm ωm', H (diagAssemble ωb ωp ωm) = H (diagAssemble ωb ωp ωm') :=
      fun ωb ωp ωm ωm' => by dsimp [H]; rw [hF_dep ωb ωp ωm ωm', hG_dep ωb ωp ωm ωm']
    have hpos := diamondTorus_diagonal_rp hβ ε hε_refl hε_strad H hH_meas hH_bdd hH_dep
    obtain ⟨_, CW, _, hCW⟩ := diamondWilsonWeight_bounded β ε
    have hint_prod (X Y : DiamondConfig M N L1 L2 → ℝ) (hXm : Measurable X) (hYm : Measurable Y)
        (hXb : ∃ C, ∀ U, |X U| ≤ C) (hYb : ∃ C, ∀ U, |Y U| ≤ C) :
        Integrable (fun U => X U * Y (diagReflConfig U) * diamondWilsonWeight β ε U)
          (dProdHaar (DiamondLink M N L1 L2)) := by
      obtain ⟨CX, hCX⟩ := hXb
      obtain ⟨CY, hCY⟩ := hYb
      refine Integrable.of_bound
        ((hXm.mul (hYm.comp hR_meas)).mul (measurable_diamondWilsonWeight β ε)).aestronglyMeasurable
        (CX * CY * max CW 0) (Filter.Eventually.of_forall fun U => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := hCX U
      have h2 := hCY (diagReflConfig U)
      have h3 : |diamondWilsonWeight β ε U| ≤ max CW 0 := by
        have hpw : 0 < diamondWilsonWeight β ε U := Real.exp_pos _
        rw [abs_of_pos hpw]; exact (hCW U).2.trans (le_max_left _ _)
      have hCX0 : 0 ≤ CX := le_trans (abs_nonneg _) h1
      have hCY0 : 0 ≤ CY := le_trans (abs_nonneg _) h2
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hCX0) h3 (abs_nonneg _) (mul_nonneg hCX0 hCY0)
    have hiFF := hint_prod F F hF_meas hF_meas ⟨CF, hCF⟩ ⟨CF, hCF⟩
    have hiFG := hint_prod F G hF_meas hG_meas ⟨CF, hCF⟩ ⟨CG, hCG⟩
    have hiGF := hint_prod G F hG_meas hF_meas ⟨CG, hCG⟩ ⟨CF, hCF⟩
    have hiGG := hint_prod G G hG_meas hG_meas ⟨CG, hCG⟩ ⟨CG, hCG⟩
    have hexp : (fun U => H U * H (diagReflConfig U) * diamondWilsonWeight β ε U) =
        fun U => ((t ^ 2 * (F U * F (diagReflConfig U) * diamondWilsonWeight β ε U) +
          t * (F U * G (diagReflConfig U) * diamondWilsonWeight β ε U)) +
          t * (G U * F (diagReflConfig U) * diamondWilsonWeight β ε U)) +
          (G U * G (diagReflConfig U) * diamondWilsonWeight β ε U) := by
      ext U; dsimp only [H]; ring
    have hsplit : diamondWilsonExpect β ε (fun U => H U * H (diagReflConfig U)) =
        t ^ 2 * a + 2 * t * c + b := by
      have hi1 : Integrable (fun U => t ^ 2 * (F U * F (diagReflConfig U) * diamondWilsonWeight β ε U))
          (dProdHaar (DiamondLink M N L1 L2)) := hiFF.const_mul (t ^ 2)
      have hi2 : Integrable (fun U => t * (F U * G (diagReflConfig U) * diamondWilsonWeight β ε U))
          (dProdHaar (DiamondLink M N L1 L2)) := hiFG.const_mul t
      have hi3 : Integrable (fun U => t * (G U * F (diagReflConfig U) * diamondWilsonWeight β ε U))
          (dProdHaar (DiamondLink M N L1 L2)) := hiGF.const_mul t
      have hi12 : Integrable (fun U => t ^ 2 * (F U * F (diagReflConfig U) * diamondWilsonWeight β ε U) +
          t * (F U * G (diagReflConfig U) * diamondWilsonWeight β ε U))
          (dProdHaar (DiamondLink M N L1 L2)) := hi1.add hi2
      have hi123 : Integrable (fun U => (t ^ 2 * (F U * F (diagReflConfig U) * diamondWilsonWeight β ε U) +
          t * (F U * G (diagReflConfig U) * diamondWilsonWeight β ε U)) +
          t * (G U * F (diagReflConfig U) * diamondWilsonWeight β ε U))
          (dProdHaar (DiamondLink M N L1 L2)) := hi12.add hi3
      have h1 : (∫ U, H U * H (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) =
          t ^ 2 * (∫ U, F U * F (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) +
          t * (∫ U, F U * G (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) +
          t * (∫ U, G U * F (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) +
          (∫ U, G U * G (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) := by
        rw [hexp, integral_add hi123 hiGG, integral_add hi12 hi3, integral_add hi1 hi2,
          integral_const_mul, integral_const_mul, integral_const_mul]
      have hZne : diamondWilsonZ β ε ≠ 0 := (diamondWilsonZ_pos β ε).ne'
      unfold diamondWilsonExpect
      rw [h1]
      have hsym' : (∫ U, G U * F (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) =
          (∫ U, F U * G (diagReflConfig U) * diamondWilsonWeight β ε U ∂dProdHaar (DiamondLink M N L1 L2)) := by
        have := congrArg (· * diamondWilsonZ β ε) hsym
        unfold c diamondWilsonExpect at this
        rwa [div_mul_cancel₀ _ hZne, div_mul_cancel₀ _ hZne] at this
      rw [hsym']
      dsimp only [a, b, c, diamondWilsonExpect]
      field_simp [hZne]
      ring
    linarith
  change c ^ 2 ≤ a * b
  by_cases ha0 : a = 0
  · have hlin (t : ℝ) : 0 ≤ 2 * t * c + b := by have := hquad t; rw [ha0] at this; linarith
    have hc0 : c = 0 := by
      by_contra hne
      have := hlin (-(b + 1) / (2 * c))
      have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hne
      field_simp [h2c] at this
      linarith
    rw [hc0, ha0]; norm_num
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have := hquad (-c / a)
    have hcalc : (-c / a) ^ 2 * a + 2 * (-c / a) * c + b = b - c ^ 2 / a := by
      field_simp [hap.ne']; ring
    rw [hcalc] at this
    have hle : c ^ 2 / a ≤ b := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hap).mp hle

/-! ### 6. Untwisted and $k_{12} = 1$ Spatially Twisted Specializations -/

/-- Untwisted plaquette sign assignment (`ε ≡ 1`). -/
def untwistedSign {M N L1 L2 : ℕ} (_p : DiamondPlaq M N L1 L2) : ℝ := 1

/-- $k_{12} = 1$ spatial twist sign assignment: flips the sign of `(1, 2)`-plaquettes
at `(x₁, x₂) = (0, 0)` (for all `(u, v)`), preserving all other plaquettes. -/
def k12TwistSign {M N L1 L2 : ℕ} (p : DiamondPlaq M N L1 L2) : ℝ :=
  if p.2.1.1 = 1 ∧ p.2.1.2 = 2 ∧ p.1.2.1 = 0 ∧ p.1.2.2 = 0
  then -1 else 1

lemma k12TwistSign_diagReflPlaq {M N L1 L2 : ℕ} [NeZero N] (p : DiamondPlaq M N L1 L2) :
    k12TwistSign (diagReflPlaq p) = k12TwistSign p := by
  rcases p with ⟨⟨⟨⟨u, v⟩, hpar⟩, ⟨x1, x2⟩⟩, ⟨⟨μ, ν⟩, hμν⟩⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  all_goals rfl

lemma k12TwistSign_strad {M N L1 L2 : ℕ} {p : DiamondPlaq M N L1 L2}
    (hp : diagPlaqSide p = .strad) : k12TwistSign p = 1 := by
  rcases p with ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
  fin_cases μ <;> fin_cases ν <;> dsimp only at * <;> try exact absurd hμν (by decide)
  · rw [diagPlaqSide_01 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_02 _ rfl rfl] at hp; split_ifs at hp
  · rfl
  · rw [diagPlaqSide_12 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_13 _ rfl rfl] at hp; split_ifs at hp
  · rw [diagPlaqSide_23 _ rfl rfl] at hp; split_ifs at hp

/-- Untwisted 4D `SU(2)` diamond-torus diagonal hyperplane reflection positivity ($\Theta_{03}$). -/
theorem diamondTorus_untwisted_diagonal_rp {M N L1 L2 : ℕ}
    [NeZero M] [NeZero N] [NeZero L1] [NeZero L2] {β : ℝ} (hβ : 0 ≤ β)
    (F : DiamondConfig M N L1 L2 → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ ωb ωp ωm ωm', F (diagAssemble ωb ωp ωm) = F (diagAssemble ωb ωp ωm')) :
    0 ≤ diamondWilsonExpect β untwistedSign (fun U => F U * F (diagReflConfig U)) :=
  diamondTorus_diagonal_rp hβ untwistedSign (fun _ => rfl) (fun _ _ => rfl) F hF_meas hF_bdd hF_dep

/-- $k_{12} = 1$ spatially twisted 4D `SU(2)` diamond-torus diagonal hyperplane reflection
positivity ($\Theta_{03}$). -/
theorem diamondTorus_k12_twisted_diagonal_rp {M N L1 L2 : ℕ}
    [NeZero M] [NeZero N] [NeZero L1] [NeZero L2] {β : ℝ} (hβ : 0 ≤ β)
    (F : DiamondConfig M N L1 L2 → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ ωb ωp ωm ωm', F (diagAssemble ωb ωp ωm) = F (diagAssemble ωb ωp ωm')) :
    0 ≤ diamondWilsonExpect β k12TwistSign (fun U => F U * F (diagReflConfig U)) :=
  diamondTorus_diagonal_rp hβ k12TwistSign k12TwistSign_diagReflPlaq
    (fun _ hp => k12TwistSign_strad hp) F hF_meas hF_bdd hF_dep

/-- $k_{12} = 1$ spatially twisted 4D `SU(2)` diamond-torus diagonal hyperplane Cauchy–Schwarz. -/
theorem diamondTorus_k12_twisted_diagonal_rp_cs {M N L1 L2 : ℕ}
    [NeZero M] [NeZero N] [NeZero L1] [NeZero L2] {β : ℝ} (hβ : 0 ≤ β)
    (F G : DiamondConfig M N L1 L2 → ℝ)
    (hF_meas : Measurable F) (hF_bdd : ∃ C : ℝ, ∀ U, |F U| ≤ C)
    (hF_dep : ∀ ωb ωp ωm ωm', F (diagAssemble ωb ωp ωm) = F (diagAssemble ωb ωp ωm'))
    (hG_meas : Measurable G) (hG_bdd : ∃ C : ℝ, ∀ U, |G U| ≤ C)
    (hG_dep : ∀ ωb ωp ωm ωm', G (diagAssemble ωb ωp ωm) = G (diagAssemble ωb ωp ωm')) :
    diamondWilsonExpect β k12TwistSign (fun U => F U * G (diagReflConfig U)) ^ 2 ≤
      diamondWilsonExpect β k12TwistSign (fun U => F U * F (diagReflConfig U)) *
        diamondWilsonExpect β k12TwistSign (fun U => G U * G (diagReflConfig U)) :=
  diamondTorus_diagonal_rp_cs hβ k12TwistSign k12TwistSign_diagReflPlaq
    (fun _ hp => k12TwistSign_strad hp) F G hF_meas hF_bdd hF_dep hG_meas hG_bdd hG_dep

#print axioms halfTr_diamondPlaqHolonomy_diagRefl
#print axioms diagReflLink_eq_self_of_bdy
#print axioms diagLinkSide_diagReflLink_of_pos
#print axioms diagLinkSide_diagReflLink_of_neg
#print axioms halfTr_stradPlaq_eq_sum
#print axioms diamondTorus_diagonal_rp
#print axioms diamondTorus_diagonal_rp_cs
#print axioms diamondTorus_untwisted_diagonal_rp
#print axioms diamondTorus_k12_twisted_diagonal_rp
#print axioms diamondTorus_k12_twisted_diagonal_rp_cs

end MathIR.YM.SU2DiamondTorusDiagonalReflectionPositivityBridge
