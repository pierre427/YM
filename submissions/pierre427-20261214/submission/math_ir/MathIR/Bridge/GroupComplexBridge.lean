/-
  MathIR/Bridge/GroupComplexBridge.lean
  -------------------------------------
  Phase 4 Pilot C:
  Bidirectional finite-group lowering (`FinGroupTable ↔ Mathlib Group`) and
  binary (`F_2`) chain-complex boundary-squared-zero bridge (`F2Mat → Matrix ZMod 2`):
    1. Soundness: any valid `FinGroupTable n` (`isValidGroupTable t = true`) constructs
       a genuine Mathlib `Group (Fin n)` instance (`FinGroupTable.toGroup`).
    2. Completeness / Lowering: any Mathlib `Group G` equipped with an explicit
       enumeration `e : G ≃ Fin n` lowers to `FinGroupTable.ofGroup e`, passes
       `isValidGroupTable`, and its reconstructed `Group` is isomorphic (`MulEquiv`) to `G`.
    3. Concrete control: the quaternion table `Q_8` (order 8; `q8Table_valid_and_nonabelian`
       checks validity and non-commutativity), plus finite Haar averaging invariance for ANY
       finite group (`finite_haar_left_invariant`). Finite `Q_8` averaging is NOT continuous
       `SU(2)` Haar integration. (No `ZMod 4` or `S_3` control is declared in this module.)
    4. `F_2` Chain Complex Bridge (`checkBoundarySqZero_sound_zmod2`): executable
       `checkBoundarySqZero d1 d2 = true` implies `interpZMod2 d1 * interpZMod2 d2 = 0`
       in Mathlib `Matrix (Fin m) (Fin n) (ZMod 2)`.
-/

import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import MathIR.Core.Schema

open scoped BigOperators
open MathIR.Core

namespace MathIR.Bridge.GroupComplex

/-- Wrapper carrier type for a group constructed from a verified `FinGroupTable n`. -/
structure TableElem (n : Nat) (t : FinGroupTable n) where
  val : Fin n
  deriving DecidableEq

/-- Construct a genuine Mathlib `Group` instance from any verified `FinGroupTable n`. -/
@[implicit_reducible]
def FinGroupTable.toGroup {n : Nat} (t : FinGroupTable n)
    (hvalid : isValidGroupTable t = true) : Group (TableElem n t) where
  mul a b := ⟨t.mul a.val b.val⟩
  one := ⟨t.one⟩
  inv a := ⟨t.inv a.val⟩
  mul_assoc a b c := by
    unfold isValidGroupTable at hvalid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hvalid
    exact congrArg TableElem.mk (hvalid.2 a.val b.val c.val)
  one_mul a := by
    unfold isValidGroupTable at hvalid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hvalid
    exact congrArg TableElem.mk (hvalid.1.1 a.val).1
  mul_one a := by
    unfold isValidGroupTable at hvalid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hvalid
    exact congrArg TableElem.mk (hvalid.1.1 a.val).2
  inv_mul_cancel a := by
    unfold isValidGroupTable at hvalid
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      decide_eq_true_eq] at hvalid
    exact congrArg TableElem.mk (hvalid.1.2 a.val).1

/-- Lower ANY Mathlib `Group G` with an explicit enumeration `e : G ≃ Fin n`
    into a `FinGroupTable n`. -/
def FinGroupTable.ofGroup {G : Type*} [Group G] {n : Nat} (e : G ≃ Fin n) : FinGroupTable n where
  mul a b := e (e.symm a * e.symm b)
  one := e 1
  inv a := e (e.symm a)⁻¹

/-- Every lowered Mathlib group passes the executable `isValidGroupTable` checker. -/
theorem isValidGroupTable_ofGroup {G : Type*} [Group G] {n : Nat} (e : G ≃ Fin n) :
    isValidGroupTable (FinGroupTable.ofGroup e) = true := by
  unfold isValidGroupTable FinGroupTable.ofGroup
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq]
  refine ⟨⟨fun a => ?_, fun a => ?_⟩, fun a b c => ?_⟩
  · simp
  · simp
  · simp [mul_assoc]

/-- **Bidirectional Equivalence (`groupEquivOfTable`):**
    Lowering a Mathlib `Group G` via `e : G ≃ Fin n` and reconstructing via `toGroup`
    yields a genuine Mathlib `MulEquiv` (`G ≃* TableElem n (ofGroup e)`). -/
def groupEquivOfTable {G : Type*} [Group G] {n : Nat} (e : G ≃ Fin n) :
    letI := FinGroupTable.toGroup (FinGroupTable.ofGroup e) (isValidGroupTable_ofGroup e)
    G ≃* TableElem n (FinGroupTable.ofGroup e) :=
  letI := FinGroupTable.toGroup (FinGroupTable.ofGroup e) (isValidGroupTable_ofGroup e)
  { toFun := fun g => ⟨e g⟩
    invFun := fun x => e.symm x.val
    left_inv := fun g => e.symm_apply_apply g
    right_inv := fun x => by cases x; simp
    map_mul' := fun g h => by
      have hval : (⟨e (g * h)⟩ : TableElem n (FinGroupTable.ofGroup e)).val =
          ((⟨e g⟩ : TableElem n (FinGroupTable.ofGroup e)) * ⟨e h⟩).val := by
        change e (g * h) = e (e.symm (e g) * e.symm (e h))
        simp
      cases hmk : ((⟨e g⟩ : TableElem n (FinGroupTable.ofGroup e)) * ⟨e h⟩) with
      | mk v =>
        simp only [hmk] at hval
        exact congrArg TableElem.mk hval }

/-- Exact finite Haar left-invariance for ANY finite group `G` (`[Fintype G] [Group G]`):
    left-translating any real-valued function `f : G → ℝ` leaves its finite average invariant. -/
theorem finite_haar_left_invariant {G : Type*} [Group G] [Fintype G]
    (f : G → ℝ) (g : G) :
    (∑ x : G, f (g * x)) / (Fintype.card G : ℝ) = (∑ x : G, f x) / (Fintype.card G : ℝ) := by
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g) (fun x => f (g * x)) f (fun _ => rfl)

-- Concrete verified non-Abelian quaternion group `Q_8` table (order 8):
-- Encoding: 0=1, 1=-1, 2=i, 3=-i, 4=j, 5=-j, 6=k, 7=-k.
def q8Mul (a b : Fin 8) : Fin 8 :=
  match a.1, b.1 with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 5 | 2, 7 => 4
  | 3, 1 => 2 | 3, 2 => 0 | 3, 3 => 1 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 4 | 3, 7 => 5
  | 4, 1 => 5 | 4, 2 => 7 | 4, 3 => 6 | 4, 4 => 1 | 4, 5 => 0 | 4, 6 => 2 | 4, 7 => 3
  | 5, 1 => 4 | 5, 2 => 6 | 5, 3 => 7 | 5, 4 => 0 | 5, 5 => 1 | 5, 6 => 3 | 5, 7 => 2
  | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 3 | 6, 5 => 2 | 6, 6 => 1 | 6, 7 => 0
  | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 2 | 7, 5 => 3 | 7, 6 => 0 | 7, 7 => 1
  | _, _ => 0

def q8Inv (a : Fin 8) : Fin 8 :=
  match a.1 with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  | _ => 0

def q8Table : FinGroupTable 8 := ⟨q8Mul, 0, q8Inv⟩

theorem q8Table_valid_and_nonabelian :
    isValidGroupTable q8Table = true ∧ q8Table.mul 2 4 ≠ q8Table.mul 4 2 := by
  decide

-- ============================================================================
-- Binary (`F_2`) Chain-Complex Boundary Bridge (`Matrix (Fin m) (Fin n) (ZMod 2)`)
-- ============================================================================

def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

def interpZMod2 {m n : Nat} (M : F2Mat m n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  fun i j => boolToZMod2 (M i j)

lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

lemma foldl_xor_eq_sum {α : Type} (l : List α) (f : α → Bool) (init : Bool) :
    boolToZMod2 (l.foldl (fun acc x => xor acc (f x)) init) =
      boolToZMod2 init + (l.map (fun x => boolToZMod2 (f x))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToZMod2_xor, add_assoc]

lemma f2Dot_eq_zmod2_sum {k : Nat} (u v : Fin k → Bool) :
    boolToZMod2 (f2Dot u v) = ∑ t : Fin k, boolToZMod2 (u t) * boolToZMod2 (v t) := by
  unfold f2Dot
  rw [foldl_xor_eq_sum]
  have h0 : boolToZMod2 false = 0 := rfl
  rw [h0, zero_add]
  simp only [boolToZMod2_and]
  simp [Fin.sum_univ_def]

/-- **Pilot C Chain-Complex Soundness Theorem (`checkBoundarySqZero_sound_zmod2`):**
    If the executable binary checker `checkBoundarySqZero d1 d2 = true`, then
    the interpreted Mathlib `ZMod 2` boundary matrices satisfy `d1 * d2 = 0`! -/
theorem checkBoundarySqZero_sound_zmod2 {m k n : Nat} (d1 : F2Mat m k) (d2 : F2Mat k n)
    (hok : checkBoundarySqZero d1 d2 = true) :
    interpZMod2 d1 * interpZMod2 d2 = 0 := by
  unfold checkBoundarySqZero at hok
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hok
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, interpZMod2]
  rw [← f2Dot_eq_zmod2_sum, hok i j]
  rfl

end MathIR.Bridge.GroupComplex
