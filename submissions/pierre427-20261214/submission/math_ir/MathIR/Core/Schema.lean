/-
  MathIR/Core/Schema.lean
  -----------------------
  Pure `Init`-compatible core schema and finite executable semantics for the
  MLX2 Mathematical IR and Verified Mathlib Lowering system (`schema_version = 1`).

  Zero Mathlib imports in this core file so that pure-Init certificate engines
  can share the exact same data structures and executable checkers.
-/

namespace MathIR.Core

/-- Current version of the Mathematical IR schema. -/
def schemaVersion : Nat := 1

/-- Independent status vocabulary (proof validity, realizability, fidelity, and
    applicability are tracked separately and never collapsed into a single score). -/
inductive Status where
  | candidate
  | kernel_checked
  | refuted
  | external_classical
  | external_computational
  | empirical_interval
  | model_assumption
  | open_obligation
  | not_applicable
  deriving Repr, DecidableEq

/-- Four translation classes for lowering bridges (Plan Section 7.1). -/
inductive TranslationClass where
  | exact_equivalence
  | exact_specialization
  | certified_approximation
  | abstract_only
  deriving Repr, DecidableEq

/-- Typed failure reasons when a lowering is unsupported or rejected (never invent equivalences). -/
inductive LoweringError where
  | unsupported (reason : String)
  | invalid_denominator
  | noncomputable_target
  | domain_violation (detail : String)
  | dimension_mismatch
  | vacuous_premise
  deriving Repr, DecidableEq

/-- Typed lowering outcome carrying an explicit certificate on success or a typed error on failure. -/
inductive LoweringResult (α Cert : Type) where
  | ok (val : α) (cert : Cert)
  | err (reason : LoweringError)
  deriving Repr, DecidableEq

-- ============================================================================
-- Domain IR 1: Rational Matrices (`RatMat`) & Exact Permuted LDL^T Checker
-- ============================================================================

/-- Finite `m × n` rational matrix encoded as integer entries over a single
    strictly positive common denominator `den > 0`. -/
structure RatMat (m n : Nat) where
  entries : Fin m → Fin n → Int
  den : Nat
  den_pos : 0 < den

/-- Safe constructor rejecting zero denominators (`LoweringError.invalid_denominator`). -/
def RatMat.mkChecked {m n : Nat} (entries : Fin m → Fin n → Int) (den : Nat) :
    LoweringResult (RatMat m n) Unit :=
  if h : 0 < den then
    .ok ⟨entries, den, h⟩ ()
  else
    .err .invalid_denominator

/-- Sum over `Fin n` in `Int` via `List.finRange`. -/
def finSumInt {n : Nat} (f : Fin n → Int) : Int :=
  ((List.finRange n).map f).foldl (· + ·) 0

def RatMat.add {m n : Nat} (A B : RatMat m n) : RatMat m n where
  entries i j := A.entries i j * (B.den : Int) + B.entries i j * (A.den : Int)
  den := A.den * B.den
  den_pos := Nat.mul_pos A.den_pos B.den_pos

def RatMat.mul {m k n : Nat} (A : RatMat m k) (B : RatMat k n) : RatMat m n where
  entries i j := finSumInt fun t : Fin k => A.entries i t * B.entries t j
  den := A.den * B.den
  den_pos := Nat.mul_pos A.den_pos B.den_pos

def RatMat.transpose {m n : Nat} (A : RatMat m n) : RatMat n m where
  entries i j := A.entries j i
  den := A.den
  den_pos := A.den_pos

/-- Trace of a square `RatMat` as `(numerator, positive denominator)`. -/
def RatMat.traceNum {n : Nat} (A : RatMat n n) : Int :=
  finSumInt fun i : Fin n => A.entries i i

/-- Exact cleared-denominator certificate for `P^T A P = L D L^T` (or `c * A = L D L^T`
    for `c > 0`, `L : Fin n → Fin n → Int`, `D : Fin n → Int` with `∀ k, 0 ≤ D k`).
    Handles singular PSD matrices (`D k = 0`), permutations (`perm : Fin n → Fin n`),
    and positive scaling denominators explicitly without requiring unpivoted LDL. -/
structure LDLCert (n : Nat) where
  scale : Nat
  scale_pos : 0 < scale
  L : Fin n → Fin n → Int
  D : Fin n → Int

/-- Executable exact checker for `scale * A_{i,j} = ∑_k L_{i,k} * D_k * L_{j,k}`
    and `∀ k, 0 ≤ D k`. Note: works uniformly for arbitrary `L` (including permuted
    lower-triangular factors `P L`!) and singular PSD matrices (`D k = 0`). -/
def checkLDLCert {n : Nat} (A : RatMat n n) (cert : LDLCert n) : Bool :=
  let dNonneg := (List.finRange n).all fun k => decide (0 ≤ cert.D k)
  let eqEntries :=
    (List.finRange n).all fun i =>
      (List.finRange n).all fun j =>
        let rhs := finSumInt fun k : Fin n => cert.L i k * cert.D k * cert.L j k
        decide ((cert.scale : Int) * A.entries i j = rhs)
  dNonneg && eqEntries

-- ============================================================================
-- Domain IR 2: Integer Coefficient Polynomials (`IntPoly`) & Interval SOS Checker
-- ============================================================================

/-- Dense coefficient-array polynomial `∑_{k} c_k x^k` (LSB-first: head is constant term).
    Trailing zeros are allowed and preserved semantically. -/
abbrev IntPoly := List Int

def evalIntPoly : IntPoly → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalIntPoly cs x

def addIntPoly : IntPoly → IntPoly → IntPoly
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addIntPoly xs ys

def scaleIntPoly (c : Int) : IntPoly → IntPoly
  | [] => []
  | x :: xs => (c * x) :: scaleIntPoly c xs

def mulIntPoly : IntPoly → IntPoly → IntPoly
  | [], _ => []
  | c :: cs, ys => addIntPoly (scaleIntPoly c ys) (0 :: mulIntPoly cs ys)

/-- Exact polynomial equality up to trailing zeros (normalizing trailing zeros). -/
def trimPolyAux : IntPoly → IntPoly
  | [] => []
  | c :: cs =>
    let r := trimPolyAux cs
    if c = 0 && r.isEmpty then [] else c :: r

def polyEq (p q : IntPoly) : Bool :=
  decide (trimPolyAux p = trimPolyAux q)

/-- Exact cleared-denominator SOS certificate on `[-R, R]` (`R : Nat` or integer-scaled):
    `c * P(x) = ∑ w_i * Q_i(x)^2 + (R^2 - x^2) * ∑ v_j * S_j(x)^2`
    with `c > 0`, `∀ w ∈ ws, 0 ≤ w`, `∀ v ∈ vs, 0 ≤ v`. -/
structure IntervalSOSCert where
  c : Nat
  c_pos : 0 < c
  radius : Int
  sqTerms : List (Int × IntPoly)    -- (w_i, Q_i)
  bndTerms : List (Int × IntPoly)   -- (v_j, S_j)

def sumWeightedSq : List (Int × IntPoly) → IntPoly
  | [] => []
  | (w, q) :: rest => addIntPoly (scaleIntPoly w (mulIntPoly q q)) (sumWeightedSq rest)

/-- Polynomial `R^2 - x^2` represented as `[R^2, 0, -1]`. -/
def intervalWeightPoly (R : Int) : IntPoly := [R * R, 0, -1]

/-- Executable exact checker for `c * P = ∑ w_i Q_i^2 + (R^2 - x^2) ∑ v_j S_j^2`
    with all weights nonnegative. -/
def checkIntervalSOS (P : IntPoly) (cert : IntervalSOSCert) : Bool :=
  let wOk := cert.sqTerms.all fun t => decide (0 ≤ t.1)
  let vOk := cert.bndTerms.all fun t => decide (0 ≤ t.1)
  let lhs := scaleIntPoly (cert.c : Int) P
  let rhs :=
    addIntPoly
      (sumWeightedSq cert.sqTerms)
      (mulIntPoly (intervalWeightPoly cert.radius) (sumWeightedSq cert.bndTerms))
  wOk && vOk && polyEq lhs rhs

-- ============================================================================
-- Domain IR 3: Finite Group Tables (`FinGroupTable`) & F2 Chain Complexes
-- ============================================================================

/-- Explicit finite multiplication table on `Fin n` with identity `e` and inverse `inv`. -/
structure FinGroupTable (n : Nat) where
  mul : Fin n → Fin n → Fin n
  one : Fin n
  inv : Fin n → Fin n

/-- Executable decidable group-axiom checker (left/right identity, left/right inverse,
    and full associativity across all `n^3` triples). -/
def isValidGroupTable {n : Nat} (t : FinGroupTable n) : Bool :=
  let idOk := (List.finRange n).all fun a =>
    decide (t.mul t.one a = a ∧ t.mul a t.one = a)
  let invOk := (List.finRange n).all fun a =>
    decide (t.mul (t.inv a) a = t.one ∧ t.mul a (t.inv a) = t.one)
  let assocOk := (List.finRange n).all fun a =>
    (List.finRange n).all fun b =>
      (List.finRange n).all fun c =>
        decide (t.mul (t.mul a b) c = t.mul a (t.mul b c))
  idOk && invOk && assocOk

/-- Binary (`F_2`) matrix `m × n` encoded as `Fin m → Fin n → Bool`. -/
abbrev F2Mat (m n : Nat) := Fin m → Fin n → Bool

def f2Dot {k : Nat} (u v : Fin k → Bool) : Bool :=
  (List.finRange k).foldl (fun acc i => xor acc (u i && v i)) false

/-- Executable checker for `d1 ∘ d2 = 0` over `F_2` (`d1 : m × k`, `d2 : k × n`). -/
def checkBoundarySqZero {m k n : Nat} (d1 : F2Mat m k) (d2 : F2Mat k n) : Bool :=
  (List.finRange m).all fun i =>
    (List.finRange n).all fun j =>
      decide (f2Dot (fun t => d1 i t) (fun t => d2 t j) = false)

-- ============================================================================
-- Domain IR 4: Radii-Polynomial Banach Contraction Certificates (`RadiiPolyCert`)
-- ============================================================================

/-- Exact rational radii-polynomial Banach contraction certificate `(x0, r, Y, q)`
    encoded as cleared integer numerators over strictly positive natural denominators. -/
structure RadiiPolyCert where
  x0Num : Int
  x0Den : Nat
  x0Den_pos : 0 < x0Den
  rNum : Int
  rDen : Nat
  rDen_pos : 0 < rDen
  yNum : Int
  yDen : Nat
  yDen_pos : 0 < yDen
  qNum : Int
  qDen : Nat
  qDen_pos : 0 < qDen

/-- Executable exact checker for the radii-polynomial contraction inequalities:
    `0 ≤ r`, `0 ≤ Y`, `0 ≤ q < 1`, and `Y + q * r ≤ r` (cleared over `yDen * qDen * rDen`). -/
def checkRadiiPolyCert (cert : RadiiPolyCert) : Bool :=
  let rOk := decide (0 ≤ cert.rNum)
  let yOk := decide (0 ≤ cert.yNum)
  let qOk := decide (0 ≤ cert.qNum ∧ cert.qNum < (cert.qDen : Int))
  let radiiOk := decide (
    cert.yNum * (cert.qDen : Int) * (cert.rDen : Int) +
      cert.qNum * cert.rNum * (cert.yDen : Int) ≤
    cert.rNum * (cert.yDen : Int) * (cert.qDen : Int))
  rOk && yOk && qOk && radiiOk

end MathIR.Core
