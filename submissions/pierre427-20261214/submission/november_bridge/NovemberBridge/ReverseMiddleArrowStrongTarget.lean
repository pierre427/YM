import NovemberBridge.ReverseMiddleArrowTarget
import NovemberBridge.IRClaimSharpWilson

/-! # A locality-carrying node A: measure-level representation (open Props)

`Represents` compares only `log Z` up to a free vacuum density, so node A
(`ReverseMiddle.GoodASharp`) is satisfied by a constant density whenever the bare cube deficit is
small (`ReverseMiddle.Degeneracy.goodASharp_of_deficit`). This file adds a measure-level clause.

## Definitions

* `fineSite M n x μ k`: the site `M x + k e_μ` of the fine torus `(ℤ/Mn)^4`.
* `straightBlock M n ω`: the gauge-covariant straight-line block map. The coarse link `(x, μ)`
  gets the ordered product of the `M` fine links from `M x` to `M x + M e_μ`. A coarse plaquette
  holonomy is then a fine `M × M` Wilson loop.
* `LocalIn n r F`: the coarse observable `F` depends only on links with base site in
  `[0, 2r]^4`.
* `RepresentsMeasure M n β h r ε`: for every measurable coarse observable `F` with `|F| ≤ 1`
  that is local in `[0, 2r]^4`, the bare periodic Wilson expectation of `F ∘ straightBlock` on the
  fine torus of side `M n` (weight `exp(β Σ_p ½ReTr U_p)`, written as
  `fvGibbsExp (effAction (wilsonDensity β) (M n))`) is within `ε` of the expectation of `F` in the
  effective theory `exp(Σ_x h ∘ τ_x)` on the coarse torus of side `n`.
* `GoodAStrong Adm r ρ ε n β`: `GoodASharp` with the same witness and, in addition,
  `RepresentsMeasure` at the coarse side `n`.
* `ReverseMiddleArrowStrong Adm κw r ρ ε n` (**open**): `∀ β ≥ 0, GoodB Adm κw β → GoodAStrong …`.

`ReverseMiddle.Degeneracy.reverseMiddleArrow_of_strong`: the strong arrow implies the arrow.

## Why the clause has content

With a gauge-covariant block map, a constant density (product Haar on the coarse links) satisfies
`RepresentsMeasure` only if the blocked fine Wilson loops inside the box are jointly within `ε`
of Haar: a decorrelation statement at scale `M`, not a statement about one free-energy
difference. A non-covariant map would be degenerate again: links of the fine torus that contain
no closed loop are exactly i.i.d. Haar under the gauge-invariant Wilson measure, so selecting such
links reproduces product Haar for every `β`. That is why the block map is fixed here and not
existentially quantified. Not proved here: any instance of `RepresentsMeasure` beyond the trivial
`M = 1`, `h = wilsonDensity β`, `ε ≥ 0` case.

scope: "exploratory_research". classification: definitions + open target Props.
what_it_does_not_establish:
- Does NOT prove `ReverseMiddleArrowStrong` for any parameters.
- Does NOT relate `RepresentsMeasure` to the cube deficit.
-/

set_option autoImplicit false

noncomputable section

namespace NovemberBridge.ReverseMiddle

open MathIR.YM.SU2WilsonBoxPurity MathIR.YM.CanonicalStrongCouplingMixing
open MathIR.Bridge.CompactGroupOSInstantiation (SU2Mat)
open NovemberBridge.TwoChainEndpoint NovemberBridge.ThreeRegionLoop NovemberBridge.IRSharp

/-- The fine site `M x + k e_μ` on the torus of side `M n`. -/
def fineSite (M n : ℕ) [NeZero (M * n)] (x : TorusSite n) (μ : Fin 4) (k : ℕ) :
    TorusSite (M * n) :=
  fun ν => ⟨(M * (x ν : ℕ) + if ν = μ then k else 0) % (M * n), Nat.mod_lt _ (NeZero.pos _)⟩

/-- Gauge-covariant straight-line block map: coarse link `(x, μ)` ↦ ordered product of the `M`
fine links from `M x` in direction `μ`. -/
def straightBlock (M n : ℕ) [NeZero (M * n)] (ω : TorusLink (M * n) → SU2Mat) :
    TorusLink n → SU2Mat :=
  fun e => (List.ofFn fun k : Fin M => ω ⟨fineSite M n e.site e.dir k, e.dir⟩).prod

/-- The coarse observable depends only on links with base site in `[0, 2r]^4`. -/
def LocalIn (n r : ℕ) (F : (TorusLink n → SU2Mat) → ℝ) : Prop :=
  ∀ ω ω' : TorusLink n → SU2Mat, (∀ e : TorusLink n, (∀ ν, (e.site ν : ℕ) ≤ 2 * r) → ω e = ω' e) →
    F ω = F ω'

/-- **Measure-level representation.** Local bounded observables of the straight-line blocked bare
theory on the torus of side `M n` match the effective theory of `h` on the torus of side `n`
within `ε`. -/
def RepresentsMeasure (M n : ℕ) [NeZero n] [NeZero (M * n)] (β : ℝ) (h : LocalObs4D) (r : ℕ)
    (ε : ℝ) : Prop :=
  ∀ F : (TorusLink n → SU2Mat) → ℝ, Measurable F → (∀ ω, |F ω| ≤ 1) → LocalIn n r F →
    |fvGibbsExp (E := TorusLink (M * n)) (effAction (wilsonDensity β) (M * n))
        (F ∘ straightBlock M n) -
      fvGibbsExp (E := TorusLink n) (effAction h n) F| ≤ ε

/-- **Node A with locality content.** `GoodASharp` plus the measure-level clause at side `n`. -/
def GoodAStrong (Adm : Admissible) (r : ℕ) (ρ ε : ℝ) (n : ℕ) [NeZero n] [NeZero (2 * n)]
    (β : ℝ) : Prop :=
  ∃ (M : ℕ) (_ : NeZero (M * n)) (h : LocalObs4D) (c : ℝ), 1 ≤ M ∧ Adm β (M * n) ∧
    SuppInBox h r ∧ influenceNorm h ≤ ρ ∧ Represents (M * n) β h n c ε ∧
    Represents (M * (2 * n)) β h (2 * n) c ε ∧ RepresentsMeasure M n β h r ε

/-- **Strong reverse middle arrow (open).** -/
def ReverseMiddleArrowStrong (Adm : Admissible) (κw : ℝ) (r : ℕ) (ρ ε : ℝ) (n : ℕ) [NeZero n]
    [NeZero (2 * n)] : Prop :=
  ∀ β, 0 ≤ β → GoodB Adm κw β → GoodAStrong Adm r ρ ε n β

end NovemberBridge.ReverseMiddle

end
