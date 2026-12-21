import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics.
-/

/- @MOD OAI.NumberTheory.RankCircuits.Cash.Lemmas -/
section
namespace OAI.NumberTheory.RankCircuits.Cash.Proof

section

universe u

class Setup (K : Type u) where
  f : Field K
  o : LinearOrder K
  h : letI := f; letI := o; IsStrictOrderedRing K

local instance {K : Type*} [Setup K] : Field K := Setup.f
local instance {K : Type*} [Setup K] : LinearOrder K := Setup.o
local instance {K : Type u} [Setup K] : IsStrictOrderedRing K := Setup.h

structure Q where
  p : Nat
  n : Nat
  d : Nat

variable {K : Type u} [Setup K]

noncomputable section

def val (a : Q) : K := (a.p - (a.n : K)) / (a.d + 1 : K)


def okAdd (a b c : Q) : Bool :=
  let r := Nat.add a.d 1
  let s := Nat.add b.d 1
  let t := Nat.add c.d 1
  let left := (a.p*s+b.p*r)*t + c.n*(r*s)
  let right := (a.n*s+b.n*r)*t + c.p*(r*s)
  left == right

def okMul (a b c : Q) : Bool :=
  let u := (a.d+1)*(b.d+1)
  let t := Nat.add c.d 1
  let left := (a.p*b.p+a.n*b.n)*t + c.n*u
  let right := (a.p*b.n+a.n*b.p)*t + c.p*u
  left == right

theorem add_ok (a b c : Q) (h : okAdd a b c = true) :
    val a + val b = (val c : K) := by
  unfold okAdd at h
  have h := congrArg (fun z : Nat => (z : K)) (eq_of_beq h)
  push_cast at h
  unfold val
  field_simp
  linear_combination h

theorem mul_ok (a b c : Q) (h : okMul a b c = true) :
    val a * val b = (val c : K) := by
  unfold okMul at h
  have h := congrArg (fun z : Nat => (z : K)) (eq_of_beq h)
  push_cast at h
  unfold val
  field_simp
  linear_combination h

theorem pos_ok (a : Q) (h : Nat.ble (Nat.add a.n 1) a.p = true) :
    0 < (val a : K) := div_pos
  (sub_pos.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h))) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a.d) one_pos)


def z : K := 0
def node (a b : K) : K := a+b
def leaf (c : Q) (m : K) : K := val c * m
def eps : K := 1
def pre (x : K) (n : Nat) (m : K) : K := x ^ n * m

def AddOK (a b c : K) := a+b=c
def MulOK (a b c : K) := a*b=c


theorem azl (x : K) : AddOK z x x := zero_add _
theorem azr (x : K) : AddOK x z x := add_zero _
theorem aj (x y : K) : AddOK x y (node x y) := rfl
theorem ajs (x y : K) : AddOK x y (node y x) := add_comm _ _

theorem both (x y u v s t r : K)
    (a : AddOK x u s) (b : AddOK y v t) (c : AddOK s t r) :
    AddOK (node x y) (node u v) r := by
  unfold AddOK at *
  unfold node
  subst s; subst t; subst r; exact add_add_add_comm ..

theorem left0 (x y u t r : K)
    (a : AddOK x u t) (b : AddOK t y r) :
    AddOK (node x y) u r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem left1 (x y u t r : K)
    (a : AddOK y u t) (b : AddOK x t r) :
    AddOK (node x y) u r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem right0 (x y u t r : K)
    (a : AddOK u x t) (b : AddOK t y r) :
    AddOK u (node x y) r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem right1 (x y u t r : K)
    (a : AddOK u y t) (b : AddOK x t r) :
    AddOK u (node x y) r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem aLeaf (m : K) (a b c : Q) (h : okAdd a b c = true) :
    AddOK (leaf a m) (leaf b m) (leaf c m) := by
  unfold AddOK leaf; rw [← add_mul, add_ok _ _ _ h]

theorem cLeaf (m : K) (a b : Q) (h : okAdd a b ⟨0, 0, 0⟩ = true) :
    AddOK (leaf a m) (leaf b m) z := by
  unfold AddOK leaf z
  rw [← add_mul, add_ok _ _ _ h]
  simp [val]


theorem mzl (x : K) : MulOK z x z := zero_mul _
theorem mzr (x : K) : MulOK x z z := mul_zero _

theorem mulL (x y u s t r : K)
    (a : MulOK x u s) (b : MulOK y u t) (c : AddOK s t r) :
    MulOK (node x y) u r := by
  unfold MulOK at *
  unfold node
  rw [add_mul, a, b]; exact c

theorem mulR (x y u s t r : K)
    (a : MulOK u x s) (b : MulOK u y t) (c : AddOK s t r) :
    MulOK u (node x y) r := by
  unfold MulOK at *
  unfold node
  rw [mul_add, a, b]; exact c

theorem mLeaf (m n r : K) (a b c : Q)
    (h : MulOK m n r) (p : okMul a b c = true) :
    MulOK (leaf a m) (leaf b n) (leaf c r) := by
  unfold MulOK leaf
  unfold MulOK at h
  rw [mul_mul_mul_comm, h, mul_ok _ _ _ p]

theorem epsL (x : K) : MulOK eps x x := one_mul _
theorem epsR (x : K) : MulOK x eps x := mul_one _

theorem preL (x u v r : K) (n : Nat) (h : MulOK u v r) :
    MulOK (pre x n u) v (pre x n r) := by
  unfold MulOK at *
  unfold pre; rw [mul_assoc, h]

theorem preR (x u v r : K) (n : Nat) (h : MulOK u v r) :
    MulOK u (pre x n v) (pre x n r) := by
  unfold MulOK at *
  unfold pre; rw [mul_left_comm, h]

theorem preB (x u v r : K) (m n : Nat) (h : MulOK u v r) :
    MulOK (pre x m u) (pre x n v) (pre x (Nat.add m n) r) := by
  unfold MulOK at *
  unfold pre
  rw [mul_mul_mul_comm, h, ← pow_add]
  rfl


inductive Kind
  | eq | ge | gt
  deriving BEq, Inhabited, Repr

def Kind.add : Kind → Kind → Kind
  | .eq, b => b
  | a, .eq => a
  | .ge, .ge => .ge
  | _, _ => .gt

def Kind.mul : Kind → Kind → Kind
  | .eq, _ | _, .eq => .eq
  | .gt, .gt => .gt
  | _, _ => .ge

def Holds (k : Kind) (x : K) : Prop :=
  match k with
  | .eq => x = 0
  | .ge => 0 ≤ x
  | .gt => 0 < x

theorem hadd (a b : Kind) (x y r : K) (h : Holds a x) (j : Holds b y)
    (p : AddOK x y r) : Holds (a.add b) r := by
  unfold AddOK at p
  subst r
  cases a <;> cases b <;> dsimp [Holds, Kind.add] at *
  all_goals first | simpa [h] using j | simpa [j] using h |
    exact add_nonneg h j | exact add_pos_of_nonneg_of_pos h j |
    exact add_pos_of_pos_of_nonneg h j | exact add_pos h j

theorem hge (a : Kind) (x : K) (h : Holds a x) : Holds .ge x := by
  cases a <;> dsimp [Holds] at *
  · exact h.ge
  · exact h
  · exact h.le

theorem hmul (a b : Kind) (x y r : K) (h : Holds a x) (j : Holds b y)
    (p : MulOK x y r) : Holds (a.mul b) r := by
  have hx : 0 ≤ x := hge a x h
  have hy : 0 ≤ y := hge b y j
  unfold MulOK at p
  subst r
  cases a <;> cases b <;> dsimp [Holds, Kind.mul] at *
    <;> first | exact mul_nonneg hx hy | exact mul_pos h j |
        exact mul_eq_zero_of_left h _ | exact mul_eq_zero_of_right _ j

theorem heqMul (x y r : K) (h : Holds .eq x) (p : MulOK x y r) :
    Holds .eq r := by
  change x = 0 at h
  exact Eq.trans (Eq.symm p) (mul_eq_zero_of_left h _)

theorem hsq (x r : K) (p : MulOK x x r) : Holds .ge r := by
  unfold MulOK at p
  subst r; exact mul_self_nonneg _

theorem hpos (a : Q) (h : Nat.ble (Nat.add a.n 1) a.p = true) :
    Holds .gt (leaf a eps : K) :=
  mul_pos (pos_ok a h) one_pos

theorem hz : Holds .eq (z : K) := rfl

theorem hfalse (h : Holds .gt (z : K)) : False := lt_irrefl (0 : K) h

theorem heq (x y : K) (h : Holds .ge x) (j : Holds .ge y)
    (p : AddOK x y z) : Holds .eq x := by
  change 0 ≤ x at h
  exact le_antisymm ((le_add_of_nonneg_right j).trans (le_of_eq p)) h

theorem branchWeak (x y : K) (h : AddOK x y z) :
    Holds .ge x ∨ Holds .gt y := by
  have e : -x=y := neg_eq_of_add_eq_zero_right h
  subst y
  exact (le_or_gt 0 x).imp_right neg_pos.mpr

theorem branchStrong (x y : K) (h : AddOK x y z) :
    Holds .gt x ∨ Holds .ge y := by
  have e : -x=y := neg_eq_of_add_eq_zero_right h
  subst y
  exact (lt_or_ge 0 x).imp_right neg_nonneg.mpr

end
end
end OAI.NumberTheory.RankCircuits.Cash.Proof
end

/- @MOD OAI.NumberTheory.RankCircuits.Cash.ParseLemmas -/
section
namespace OAI.NumberTheory.RankCircuits.Cash

section

universe u v





class Embedding (X : Type v) (K : Type u) [Field K] [LinearOrder K] where
  order : LinearOrder X
  send : X → K
  mono : letI := order; StrictMono send
  discrete : Bool := false
  gap : letI := order; discrete = true → ∀ x y, x < y → send x + 1 ≤ send y := by
    intros; contradiction

instance embeddingNat (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding Nat K where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt h

instance embeddingInt (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding Int K where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Int.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Int.add_one_le_of_lt h


class Preferred (X : Type u) where
  field : Type u

namespace Proof

local instance {K : Type*} [Setup K] : Field K := Setup.f
local instance {K : Type*} [Setup K] : LinearOrder K := Setup.o
local instance {K} [Setup K] : IsStrictOrderedRing K := Setup.h

noncomputable section

variable {K : Type u} [Setup K]

def cmp {X : Type v} [LinearOrder X] (k : Kind) (x y : X) : Prop :=
  match k with
  | .eq => x = y
  | .ge => x ≤ y
  | .gt => x < y

theorem certify (k : Kind) (x y r : K) (e : y-x=r) (h : cmp k x y) : Holds k r := by
  subst r
  cases k <;> dsimp [cmp, Holds] at *
  · rw [h, sub_self]
  · exact sub_nonneg.mpr h
  · exact sub_pos.mpr h

theorem sendCmp (X : Type v) (e : Embedding X K) (k : Kind) (x y : X)
    (h : @cmp X e.order k x y) :
    cmp k (e.send x) (e.send y) := by
  let := e.order
  cases k
  · exact congrArg e.send h
  · exact e.mono.monotone h
  · exact e.mono h

theorem sendGap (X : Type v) (e : Embedding X K) (x y : X)
    (hd : e.discrete = true) (h : @cmp X e.order .gt x y) :
    cmp .ge (e.send x+1) (e.send y) := by
  exact e.gap hd x y h

theorem neCases (X : Type v) [LinearOrder X] (x y : X) (h : x ≠ y) :
    x < y ∨ y < x := lt_or_gt_of_ne h

theorem negLE (X : Type v) [LinearOrder X] (x y : X) (h : ¬ x ≤ y) :
    y < x := lt_of_not_ge h
theorem negLT (X : Type v) [LinearOrder X] (x y : X) (h : ¬ x < y) :
    y ≤ x := le_of_not_gt h

theorem normZero : (0 : K) = z := rfl
theorem normOne : (1 : K) = leaf ⟨1, 0, 0⟩ eps := by simp [leaf, val, eps]

theorem normNat (n : Nat) : (n : K) = leaf ⟨n, 0, 0⟩ eps := by simp [leaf, val, eps]
theorem normNatZero : ((0:Nat) : K) = z := by simp [z]

theorem normAtom (x : K) :
    x = leaf ⟨1, 0, 0⟩ (pre x 1 eps) := by simp [leaf, val, pre, eps]

theorem normAdd (x y p q r : K) (hx : x = p) (hy : y = q) (h : AddOK p q r) :
    x+y=r := by rw [hx, hy]; exact h

theorem normNeg (x p q : K) (hx : x = p) (h : AddOK p q z) :
    -x=q := by rw [hx]; exact neg_eq_of_add_eq_zero_right h

theorem normSub (x y p q r : K) (hx : x = p) (hy : -y = q) (h : AddOK p q r) :
    x-y=r := by rw [sub_eq_add_neg, hx, hy]; exact h

theorem normMul (x y p q r : K) (hx : x = p) (hy : y = q) (h : MulOK p q r) :
    x*y=r := by rw [hx, hy]; exact h

theorem normPowZero (x : K) :
    x^0=leaf ⟨1, 0, 0⟩ eps := by rw [pow_zero]; exact normOne

theorem normPowOne (x p : K) (hx : x=p) : x^1=p := by rwa [pow_one]

theorem powDouble (x : K) (n : Nat) (p r : K)
    (hx : x^n=p) (h : MulOK p p r) : x^(n+n)=r := by rw [pow_add, hx]; exact h
theorem powSucc (x : K) (n : Nat) (p q r : K)
    (hx : x^n=p) (hy : x=q) (h : MulOK p q r) : x^(n+1)=r := by
  rw [pow_succ, hx, hy]
  exact h

theorem invZero (x : K) (hx : x=z) : x⁻¹=z := by rw [hx]; exact inv_zero
theorem invConst (x p q : K) (hx : x=p)
    (h : MulOK p q (leaf ⟨1, 0, 0⟩ eps)) : x⁻¹=q := by
  rw [hx]; apply inv_eq_of_mul_eq_one_right
  exact Eq.trans h normOne.symm

theorem invOther (x y p q : K) (hx : x=p) (hy : y=p) (h : y⁻¹=q) :
    x⁻¹=q := by rwa [hx, ← hy]

theorem aliasBetween (x p q : K) (h : x = p) (g : x = q) : p = q := h.symm.trans g

theorem aliasRewrite (x p q : K) (h : x = p) (g : p = q) : x = q := h.trans g

theorem aliasFact (x r : K) (h : x-x=r) : Holds .eq r := by
  subst r
  exact sub_self _

def powTerm (x : K) (n : Nat) : K := x^n
end
end Proof
end
end OAI.NumberTheory.RankCircuits.Cash
end

/- @MOD OAI.NumberTheory.RankCircuits.Cash.Field -/
section
section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules

open Proof

local instance {K : Type*} [Setup K] : Field K := Setup.f
local instance {K : Type*} [Setup K] : LinearOrder K := Setup.o
local instance h {K} [Setup K] : IsStrictOrderedRing K := Setup.h

universe u

variable {K : Type u} [Setup K]

theorem div_rule (x y : K) : x / y = x * y⁻¹ := div_eq_mul_inv x y

theorem abs_rule (x : K) : 0 ≤ |x| ∧ x ≤ |x| ∧ -x ≤ |x| ∧ (|x| = x ∨ |x| = -x) :=
  ⟨abs_nonneg _, le_abs_self _, neg_le_abs _, abs_choice x⟩

theorem max_rule (x y : K) : x ≤ max x y ∧ y ≤ max x y ∧ (max x y = x ∨ max x y = y) :=
  ⟨le_max_left _ _, le_max_right _ _, max_choice x y⟩

theorem min_rule (x y : K) : min x y ≤ x ∧ min x y ≤ y ∧ (min x y = x ∨ min x y = y) :=
  ⟨min_le_left _ _, min_le_right _ _, min_choice x y⟩

theorem inv_rule (x : K) :
    (0 ≤ x⁻¹ ∨ x < 0) ∧ (x⁻¹ ≤ 0 ∨ 0 < x) ∧
    (0 < x⁻¹ ∨ x ≤ 0) ∧ (x⁻¹ < 0 ∨ 0 ≤ x) ∧
    (x = 0 ∨ x*x⁻¹ = 1) := by
  rw [inv_nonneg, inv_nonpos, inv_pos, inv_neg'']
  refine ⟨le_or_gt _ _, le_or_gt _ _, lt_or_ge _ _, lt_or_ge _ _, ?_⟩
  exact or_iff_not_imp_left.mpr fun hx => mul_inv_cancel₀ hx

theorem zpowOfNat (x : K) (n : Nat) :
    x ^ (OfNat.ofNat n : ℤ) = x ^ n :=
  zpow_natCast _ _

theorem zpowCast (x : K) (n : Nat) :
    x ^ (n : ℤ) = x ^ n := zpow_natCast _ _

theorem zpowNeg (x : K) (n : ℤ) :
    x ^ (-n) = (x ^ n)⁻¹ := zpow_neg _ _

theorem smulN (n : Nat) (x : K) :
    n • x = n*x := nsmul_eq_mul _ _

theorem castNatAdd (x y : Nat) :
    (↑(x+y) : K) = (x : K) + y := Nat.cast_add _ _

theorem castNatMul (x y : Nat) :
    (↑(x*y) : K) = (x : K) * y := Nat.cast_mul _ _

theorem castNatPow (x : Nat) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Nat.cast_pow _ _

theorem castNatMax (x y : Nat) :
    (↑(max x y) : K) = max (x : K) y := Nat.cast_max _ _

theorem castNatMin (x y : Nat) :
    (↑(min x y) : K) = min (x : K) y := Nat.cast_min _ _

theorem castNatSucc (x : Nat) :
    (↑(x.succ) : K) = (x : K) + 1 := Nat.cast_succ _

theorem castNatSub (x y : Nat) :
    (↑(x-y) : K) = max ((x : K) - y) 0 := by
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]

theorem castIntAdd (x y : Int) :
    (↑(x+y) : K) = (x : K) + y := Int.cast_add _ _

theorem castIntMul (x y : Int) :
    (↑(x*y) : K) = (x : K) * y := Int.cast_mul _ _

theorem castIntPow (x : Int) (n : Nat) :
    (↑(x^n) : K) = (x : K) ^ n := Int.cast_pow _ _

theorem castIntMax (x y : Int) :
    (↑(max x y) : K) = max (x : K) y := Int.cast_max

theorem castIntMin (x y : Int) :
    (↑(min x y) : K) = min (x : K) y := Int.cast_min

theorem castIntNeg (x : Int) :
    (↑(-x) : K) = -(x : K) := Int.cast_neg _

theorem castIntSub (x y : Int) :
    (↑(x-y) : K) = (x : K) - y := Int.cast_sub _ _

theorem castIntAbs (x : Int) :
    (↑(|x|) : K) = |(x : K)| := Int.cast_abs

theorem castIntNum (n : Nat) :
    ((OfNat.ofNat n : Int) : K) = n := Int.cast_natCast n

theorem castIntOfNat (n : Nat) :
    ((Int.ofNat n : Int) : K) = n := Int.cast_natCast n

theorem castIntNat (n : Nat) :
    ((n : Int) : K) = n := Int.cast_natCast n

theorem castIntToNat (x : Int) :
    (x.toNat : K) = max (x : K) 0 := by
  rw [← castIntNat, Int.toNat_eq_max, castIntMax, Int.cast_zero]

theorem natNonneg (x : Nat) : 0 ≤ (x : K) := Nat.cast_nonneg _

theorem natCastAlt (x : Nat) : NatCast.natCast x = (x : K) := rfl

theorem intCastAlt (x : Int) : IntCast.intCast x = (x : K) := rfl

theorem castIntNatAbs (x : Int) :
    (x.natAbs : K) = |(x : K)| := by
  rw [← castIntNat, Int.natCast_natAbs, castIntAbs]

theorem castNatPred (x : Nat) :
    (x.pred : K) = ↑(x - 1) := rfl

theorem castNatMod (x y : Nat) :
    (↑(x % y) : K) = x - y*↑(x / y) := by
  rw [eq_sub_iff_add_eq, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

theorem castNatDiv (x y : Nat) :
    (↑(x / y) : K) ≤ x ∧
    x / y * y ≤ x ∧
    (y = 0 ∨ x < (x/y+1)*y) ∧
    (x/y = 0 ∨ y > 0) := by
  refine ⟨Nat.cast_le.mpr (Nat.div_le_self x y), Nat.div_mul_le_self x y, ?_⟩
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact ⟨.inl rfl, .inl (Nat.div_zero _)⟩
  · exact ⟨.inr ((Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)), .inr hy⟩

theorem powAdd (x : K) (m n : Nat) :
    x ^ (m+n) = x^m * x^n := pow_add _ _ _

theorem powSucc (x : K) (n : Nat) :
    x ^ n.succ = x^n * x := pow_succ _ _

theorem powFacts (x : K) (n : Nat) :
    (0 ≤ x^n ∨ x < 0) ∧
    (0 < x^n ∨ x ≤ 0) ∧
    (1 ≤ x^n ∨ x < 1) :=
  ⟨(le_or_gt 0 x).imp_left fun h => pow_nonneg h _,
   (lt_or_ge 0 x).imp_left fun h => pow_pos h _,
   (le_or_gt 1 x).imp_left fun h => one_le_pow₀ h⟩

theorem smulK (x y : K) :
    x • y = x * y := rfl

theorem smulZ (n : Int) (x : K) :
    n • x = n*x := by simp




theorem fin_bound {n : Nat} (x : Fin n) :
    0 ≤ (x.val : K) ∧ x.val < n := ⟨Nat.cast_nonneg _, x.isLt⟩

instance {n : Nat} (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding (Fin n) K where
  order := inferInstance
  send x := x.val
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt (show x.val < y.val from h)

theorem decimalNeg (m d : Nat) :
    (OfScientific.ofScientific m true d : K) = m / 10^d := by
  rw [← Rat.cast_ofScientific]; change ((Rat.ofScientific m true d : ℚ) : K) = _; rw [Rat.ofScientific_true_def, Rat.mkRat_eq_div]; push_cast; rfl

theorem decimalPos (m d : Nat) :
    (OfScientific.ofScientific m false d : K) = m * 10^d := by
  rw [← Rat.cast_ofScientific]; change ((Rat.ofScientific m false d : ℚ) : K) = _; rw [Rat.ofScientific_false_def]; push_cast; rfl
end OAI.NumberTheory.RankCircuits.Cash.Rules
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Cash -/
section
section
namespace OAI.NumberTheory.RankCircuits.Cash.Rules

theorem realSqrt (x : ℝ) :
    0 ≤ √x ∧
    x ≤ √x^2 ∧
    (x < 0 ∨ √x^2 = x) ∧
    (√x = 0 ∨ 0 < x) ∧
    (x ≤ 0 ∨ 0 < √x) :=
  ⟨Real.sqrt_nonneg _,
   by rw [Real.sq_sqrt']; exact le_max_left _ _,
   (lt_or_ge x 0).imp_right Real.sq_sqrt,
   (le_or_gt x 0).imp_left Real.sqrt_eq_zero_of_nonpos,
   (le_or_gt x 0).imp_right Real.sqrt_pos.mpr⟩

theorem realFloor (x : ℝ) :
    (⌊x⌋ : ℝ) ≤ x ∧ x < ⌊x⌋ + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem realCeil (x : ℝ) :
    x ≤ (⌈x⌉ : ℝ) ∧ (⌈x⌉ : ℝ) < x+1 :=
  ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩


theorem realNFloor (x : ℝ) :
    (⌊x⌋₊ : ℝ) = ⌊x⌋.toNat := rfl

theorem realNCeil (x : ℝ) :
    (⌈x⌉₊ : ℝ) = ⌈x⌉.toNat := rfl

theorem realNorm (x : ℝ) : ‖x‖ = |x| := rfl

theorem realDist (x y : ℝ) : dist x y = |x-y| := rfl
end OAI.NumberTheory.RankCircuits.Cash.Rules
end
end

/- @MOD OAI.NumberTheory.RankCircuits.EC.Monomial -/
section
section

namespace OAI.NumberTheory.RankCircuits.EC.Monomial

noncomputable section

variable {M : Type*} [CommGroupWithZero M]

open Classical in
def val : (M →₀ ℤ) →ₗ[ℤ] Additive Mˣ :=
  Finsupp.lift _ _ _ fun x ↦ if h : x ≠ 0 then Additive.ofMul (Units.mk0 x h) else 0

def Good (x : M) (c : M → ℤ) : Prop :=
  ∃ f : M →₀ ℤ, ↑f = c ∧ (x ≠ 0 → (val f).toMul.val = x)

lemma atom (x : M) : Good x (fun i ↦ Finsupp.single x 1 i) :=
  ⟨_, rfl, by intro h; simp [val, h]⟩

lemma one (_ : M) : Good (1 : M) (fun _ ↦ 0) :=
  ⟨0, rfl, by simp⟩

variable {x y : M} {c d : M → ℤ}

lemma mul (hx : Good x c) (hy : Good y d) : Good (x*y) (fun i ↦ c i + d i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  refine ⟨f+g, rfl, fun h ↦ ?_⟩
  simp [hf (left_ne_zero_of_mul h), hg (right_ne_zero_of_mul h)]

lemma inv (hx : Good x c) : Good x⁻¹ (fun i ↦ - c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  exact ⟨-f, rfl, fun h ↦ by simp [hf (by simpa using h)]⟩

lemma div (hx : Good x c) (hy : Good y d) : Good (x/y) (fun i ↦ c i + - d i) := by
  rw [div_eq_mul_inv]
  exact mul hx (inv hy)

lemma int_pow (hx : Good x c) (n : ℤ) : Good (x ^ n) (fun i ↦ n * c i) := by
  obtain ⟨f, rfl, hf⟩ := hx
  refine ⟨n • f, ?_, fun h ↦ ?_⟩
  · funext; simp
  by_cases hn : n = 0
  · simp [hn]
  rw [Ne, zpow_eq_zero_iff hn] at h
  simp [hf h]

lemma nat_pow (hx : Good x c) (n : ℕ) : Good (x ^ n) (fun i ↦ (n : ℤ) * c i) := by
  rw [← zpow_natCast]
  exact int_pow hx _

lemma prove (hx : Good x c) (hy : Good y d) (h : ∀ i, c i = d i) (h0 : x = 0 ↔ y = 0) : x = y := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  have : f = g := Finsupp.ext h
  subst g
  by_cases hz : x = 0
  · exact hz.trans (h0.mp hz).symm
  · exact (hf hz).symm.trans (hg (h0.not.mp hz))

lemma cancel {a b : M} (e : a = b) (h : x*b = y*a) (ha : a ≠ 0) : x = y :=
  mul_right_cancel₀ ha (by rwa [←e] at h)

end

lemma int_pow_eq_zero {M : Type*} [CommGroupWithZero M] {x : M} {n : ℤ} :
    x ^ n = 0 ↔ x = 0 ∧ n ≠ 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [zpow_eq_zero_iff hn]; simp [hn]


end OAI.NumberTheory.RankCircuits.EC.Monomial
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Mist.Rule -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Mist.Rule

open Real (log exp)

variable (x y z : ℝ)

lemma log_z : x = 0 → log x = 0 := by simp +contextual

def sign (m : Bool) (x : ℝ) : Prop := cond m (x ≤ 0) (0 ≤ x)

variable (m : Bool)

lemma bridge_nn : sign m (x-y) → sign m y → sign m x := by
  cases m <;> simp [sign] <;> intros <;> linarith

lemma bridge_np : sign m (x-y) → ¬sign (!m) y → ¬sign (!m) x := by
  cases m <;> simp [sign] <;> intros <;> linarith

lemma bridge_pn : ¬sign (!m) (x-y) → sign m y → ¬sign (!m) x := by
  cases m <;> simp [sign] <;> intros <;> linarith

lemma bridge_l : sign m (x-y) → ¬ sign (!m) y → 0 ≤ log x - log y := by
  cases m <;> simp [sign]
  · exact fun e h => Real.log_le_log h e
  · rw [←Real.log_neg_eq_log x,←Real.log_neg_eq_log y]
    exact fun e h => Real.log_le_log (neg_pos.mpr h) (neg_le_neg e)

lemma bridge_s : ¬sign (!m) (x-y) → ¬ sign (!m) y → ¬ log x - log y ≤ 0 := by
  cases m <;> simp [sign]
  · exact fun e h => Real.log_lt_log h e
  · rw [←Real.log_neg_eq_log x,←Real.log_neg_eq_log y]
    exact fun e h => Real.log_lt_log (neg_pos.mpr h) (neg_lt_neg e)

lemma bridge_lr : sign (!m) (x-y) → ¬ sign (!m) x → log x - log y ≤ 0 := by
  intro hs hx
  have h : sign m (y-x) := by cases m <;> simpa [sign] using hs
  linarith [bridge_l y x m h hx]

lemma bridge_sr : ¬sign m (x-y) → ¬ sign (!m) x → ¬ 0 ≤ log x - log y := by
  intro hs hx
  have h : ¬sign (!m) (y-x) := by cases m <;> simpa [sign] using hs
  linarith [bridge_s y x m h hx]

lemma bridge_eq : x-y = 0 → log x - log y = 0 :=
  fun h => by rw [sub_eq_zero.mp h,sub_self]

lemma log_mul : x*y = z → ¬z=0 → log x + log y - log z = 0 := by
  rintro rfl h
  rw [Real.log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), sub_self]

lemma log_inv : log x⁻¹ + log x = 0 := by simp

lemma log_pow (n : ℕ) : 1 • log (x^n) = n • log x := by simp [Real.log_pow]

lemma pow_zero : x^0-1=0 := by simp

lemma exp_pos : ¬ exp x ≤ 0 := (Real.exp_pos x).not_ge

lemma sqrtn : 0 ≤ √x := Real.sqrt_nonneg x

lemma sqrtz : √x = 0 ↔ x ≤ 0 :=
  ⟨fun h => not_lt.mp fun hp => (Real.sqrt_pos_of_pos hp).ne' h, Real.sqrt_eq_zero_of_nonpos⟩

lemma sqrt_sq : 0 ≤ x → (√x)^2 - x = 0 := fun h => by rw [Real.sq_sqrt h,sub_self]

lemma log_neg : log (-x) = log x := Real.log_neg_eq_log _

lemma neg_sign : sign m (-x) ↔ sign (!m) x := by cases m <;> simp [sign]

lemma log_two_lower : ¬(100000 • log 2 - 69314 • (1:ℝ)) ≤ 0 := by
  norm_num
  linarith [Real.log_two_gt_d9]
lemma log_two_upper : ¬0 ≤ (100000 • log 2 - 69315 • (1:ℝ)) := by
  norm_num
  linarith [Real.log_two_lt_d9]

lemma log_two_pos : ¬log 2 ≤ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).not_ge

lemma log_lower (n p m : ℕ) (h : decide (2^m < (n+2)^p) = true) :
    ¬(p • log ((n+2 : ℕ) : ℝ) - m • log 2) ≤ 0 := by
  simpa [Real.log_pow] using Real.log_lt_log (by positivity : (0:ℝ) < 2^m)
    (show (2:ℝ)^m < ((n+2 : ℕ):ℝ)^p by exact_mod_cast of_decide_eq_true h)

lemma log_upper (n p m : ℕ) (h : decide ((n+2)^p < 2^m) = true) :
    ¬0 ≤ p • log ((n+2 : ℕ) : ℝ) - m • log 2 := by
  simpa [Real.log_pow] using Real.log_lt_log (by positivity)
    (show ((n+2 : ℕ):ℝ)^p < (2:ℝ)^m by exact_mod_cast of_decide_eq_true h)

lemma log_factor (n r : ℕ) :
    log ((n+2 : ℕ):ℝ) + log ((r+2 : ℕ):ℝ) =
      log (((n+2)*(r+2) : ℕ):ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

lemma log_power (n k : ℕ) :
    1 • log (((n+2)^k : ℕ):ℝ) = k • log ((n+2 : ℕ):ℝ) := by
  rw [Nat.cast_pow, log_pow]

lemma nat_one : ((1:ℕ):ℝ) - 1 = 0 := by simp
lemma nat_zero : ((0:ℕ):ℝ) = 0 := by simp

lemma pos_nat (n : ℕ) : ¬ ((n+2:ℕ):ℝ) ≤ 0 := by push Not; positivity

lemma log_pos_nat (n : ℕ) : ¬ log ((n+2:ℕ):ℝ) ≤ 0 := by
  push Not; apply Real.log_pos; exact_mod_cast (by omega : 1 < n+2)

def scale (n : ℕ) (x : ℝ) := n • x
lemma scale_row (n : ℕ) : 1 • scale n x = n • x := one_smul _ _

lemma scaleLeft (n : ℕ) :
    ((n:ℝ)*y = z) → 1 • z = n • y := by rintro rfl; simp

lemma scaleRight (n : ℕ) :
    (x*(n:ℝ) = z) → 1 • z = n • x := by rintro rfl; simp [mul_comm]

lemma scaleDiv (n : ℕ) :
    (n+2) • (x / ((n+2:ℕ):ℝ)) = 1 • x := by
  rw [one_smul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

lemma oneLeft : (1*y = z) → z = y := by rintro rfl; simp
lemma oneRight : (x*1 = z) → z = x := by rintro rfl; simp
lemma divOne : x/1 = x := by simp

def nat (n : ℕ) : ℝ := n
def absR (x : ℝ) := |x|

lemma diff_eq : x = y → x-y=0 := sub_eq_zero.mpr

lemma eq_sign : x = y → (sign m x ↔ sign m y) := by rintro rfl; rfl
lemma eq_log : x = y → log x = log y := congrArg log

end OAI.NumberTheory.RankCircuits.Mist.Rule
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Mist.Lift -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Mist

structure DiscreteLift (α : Type) [LinearOrder α] where
  f : α → ℝ
  mono : StrictMono f

def liftN : DiscreteLift ℕ := ⟨fun x => (x:ℝ), fun _ _ => Nat.cast_lt.mpr⟩
def liftZ : DiscreteLift ℤ := ⟨fun x => (x:ℝ), fun _ _ => Int.cast_lt.mpr⟩

namespace DiscreteLift

variable {α : Type} [LinearOrder α] (l : DiscreteLift α) (x y : α)

lemma le : (x ≤ y) ↔ l.f x ≤ l.f y := l.mono.le_iff_le.symm
lemma lt : (x < y) ↔ l.f x < l.f y := l.mono.lt_iff_lt.symm
lemma eq : (x = y) ↔ l.f x = l.f y := l.mono.injective.eq_iff.symm

end DiscreteLift
end OAI.NumberTheory.RankCircuits.Mist
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.Defs -/
section
section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K]



def Grow (g x y : K) : Prop := ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|




def Much (g x y : K) : Prop := ¬ Grow g y x



def AlmostLE (g x y : K) : Prop := Much g (max (x - y) 0) 1


def AlmostEq (g x y : K) : Prop := Much g (x - y) 1


end OAI.NumberTheory.RankCircuits.Growth
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.Basic -/
section
section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K]


def scale (g : K) := max 2 |g|

variable [IsStrictOrderedRing K] {x y z w g g' : K}

omit [IsStrictOrderedRing K] in
theorem two_le_scale (g : K) : 2 ≤ scale g := le_max_left _ _
theorem scale_pos (g : K) : 0 < scale g := lt_of_lt_of_le zero_lt_two (two_le_scale g)

namespace Grow

omit [IsStrictOrderedRing K] in
theorem of_abs_le (h : |x| ≤ |y|) : Growth.Grow g x y := ⟨0, by simpa using h⟩

omit [IsStrictOrderedRing K] in
theorem refl (x : K) : Growth.Grow g x x := of_abs_le le_rfl

omit [IsStrictOrderedRing K] in
theorem rfl : Growth.Grow g x x := refl x

theorem trans (h : Growth.Grow g x y) (h' : Growth.Grow g y z) : Growth.Grow g x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, hm.trans ?_⟩
  rw [pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg (scale_pos g).le _)

theorem zero (y : K) : Growth.Grow g 0 y := of_abs_le <| by simp

theorem eq_zero (h : Growth.Grow g x 0) : x = 0 := by
  obtain ⟨_, h⟩ := h; simpa using h

theorem nonzero (h : Growth.Grow g x y) (hx : x ≠ 0) : y ≠ 0 := by
  intro e; subst y; exact hx h.eq_zero

theorem mul (h : Growth.Grow g x y) (h' : Growth.Grow g z w) : Growth.Grow g (x*z) (y*w) := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [abs_mul, abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul hm hn (abs_nonneg z) ((abs_nonneg x).trans hm)

theorem pow (h : Growth.Grow g x y) (n : ℕ) : Growth.Grow g (x^n) (y^n) := by
  induction n with
  | zero => simpa using (refl (g := g) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul h


theorem scale_self (g : K) : Growth.Grow g (scale g) 1 :=
  ⟨1, by rw [abs_of_pos (scale_pos g), pow_one, abs_one, mul_one]; exact le_refl _⟩

theorem mono_scale (h : Growth.Grow g x y) (hs : Growth.Grow g' (scale g) 1) : Growth.Grow g' x y := by
  obtain ⟨n, hn⟩ := h
  have : |x| ≤ |scale g ^ n * y| := by
    rwa [abs_mul, abs_of_pos (pow_pos (scale_pos g) n)]
  exact (of_abs_le this).trans (by simpa using (hs.pow n).mul (refl y))

theorem weaken (h : Growth.Grow 2 x y) : Growth.Grow g x y :=
  h.mono_scale (by
    have : |scale 2| ≤ |scale g| := by
      rw [abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)]
      simp [scale]
    exact (of_abs_le this).trans (scale_self g))

theorem add_of_abs_le (h : |x| ≤ |y|) : Growth.Grow g (x+y) y := by
  refine ⟨1, ?_⟩; rw [pow_one]
  apply (abs_add_le x y).trans
  apply (add_le_add_left h _).trans
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (two_le_scale g) (abs_nonneg y)

theorem add (h : Growth.Grow g x z) (h' : Growth.Grow g y z) : Growth.Grow g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (add_of_abs_le e).trans h'
  · rw [add_comm]; exact (add_of_abs_le e).trans h

theorem nsmul (x : K) (n : ℕ) : Growth.Grow g (n • x) x := by
  induction n with
  | zero => simpa using (zero (g := g) x)
  | succ n ih => simpa only [succ_nsmul] using ih.add rfl

end Grow

omit [IsStrictOrderedRing K] in
theorem Much.abs_lt (h : Growth.Much g x y) : |x| < |y| := lt_of_not_ge fun e => h (.of_abs_le e)

omit [IsStrictOrderedRing K] in
theorem Much.grow (h : Growth.Much g x y) : Growth.Grow g x y := .of_abs_le h.abs_lt.le

theorem Much.nonzero (h : Growth.Much g x y) : y ≠ 0 := fun e => h (e ▸ Grow.zero x)

theorem Grow.trans_much (h : Growth.Grow g x y) (h' : Growth.Much g y z) : Growth.Much g x z :=
  fun e => h' (e.trans h)

theorem Much.trans_grow (h : Growth.Much g x y) (h' : Growth.Grow g y z) : Growth.Much g x z :=
  fun e => h (h'.trans e)

theorem Much.trans (h : Growth.Much g x y) (h' : Growth.Much g y z) : Growth.Much g x z := h.trans_grow h'.grow

theorem Much.add (h : Growth.Much g x z) (h' : Growth.Much g y z) : Growth.Much g (x+y) z := by
  rcases le_total |x| |y| with e | e
  · exact (Grow.add_of_abs_le e).trans_much h'
  · rw [add_comm]; exact (Grow.add_of_abs_le e).trans_much h

end OAI.NumberTheory.RankCircuits.Growth
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.Pack -/
section
section

namespace OAI.NumberTheory.RankCircuits.Tropic

open OAI.NumberTheory.RankCircuits.Growth

structure Pack where
  mass : Nat
  pos : Nat
  neg : Nat

namespace Pack


def plus (x y : Pack) : Pack :=
  ⟨Nat.add x.mass y.mass, Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩

def swap (x : Pack) : Pack := ⟨x.mass, x.neg, x.pos⟩

def times (x : Pack) (n : Nat) : Pack :=
  ⟨Nat.mul n x.mass, Nat.mul n x.pos, Nat.mul n x.neg⟩

def zero : Pack := ⟨0,0,0⟩

def spot (w : Nat) : Pack := ⟨1,w,0⟩

def check (base : Nat) (x : Pack) : Bool :=
  Nat.beq x.pos x.neg && !(Nat.ble base x.mass)

end Pack

section
variable {A : Type*} [AddCommGroup A]

inductive Decode (b : Nat) : (Nat → A) → Pack → A → Prop
  | nil (env) : Decode b env Pack.zero 0
  | cons (env : Nat → A) (p n : Nat) {t x}
      (next : Decode b (fun i => env (i+1)) t x) :
      Decode b env ⟨p+n+t.mass, p+b*t.pos, n+b*t.neg⟩
        (p • env 0 - n • env 0 + x)

variable {b : Nat} {f : Nat → A} {c d : Pack} {x y : A}

theorem Decode.plus (hx : Decode b f c x) (hy : Decode b f d y) :
    Decode b f (c.plus d) (x+y) := by
  change Decode b f ⟨c.mass+d.mass, c.pos+d.pos, c.neg+d.neg⟩ (x+y)
  induction hx generalizing d y with
  | nil =>
    rw [zero_add]
    simpa only [Pack.zero, zero_add] using hy
  | cons env p n next ih =>
    cases hy with
    | nil => rw [add_zero]; exact .cons env p n next
    | cons _ q m next' =>
      simpa only [mul_add, add_nsmul, sub_eq_add_neg, neg_add_rev,
    /- -/ add_assoc, add_comm, add_left_comm]
        using Decode.cons env (p+q) (n+m) (ih next')

theorem Decode.swap (hx : Decode b f c x) : Decode b f c.swap (-x) := by
  change Decode b f ⟨c.mass, c.neg, c.pos⟩ (-x)
  induction hx with
  | nil => rw [neg_zero]; exact .nil _
  | cons env p n _ ih =>
    simpa only [neg_add_rev, neg_sub, add_comm] using Decode.cons env n p ih

theorem Decode.times (hx : Decode b f c x) (n : Nat) :
    Decode b f (c.times n) (n • x) := by
  change Decode b f ⟨n*c.mass, n*c.pos, n*c.neg⟩ (n • x)
  induction n with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul, zero_nsmul]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, succ_nsmul]
    exact ih.plus hx

theorem Decode.spot (i : Nat) : Decode b f (.spot (b^i)) (f i) := by
  induction i generalizing f with
  | zero =>
    simpa [one_nsmul, Pack.spot, Pack.zero] using Decode.cons f 1 0 (.nil (b := b) _)
  | succ i ih =>
    simpa [Pack.spot, pow_succ'] using Decode.cons f 0 0 ih

theorem Decode.eq_zero (hx : Decode b f c x) (h : c.check b = true) : x = 0 := by
  have hp : c.pos = c.neg := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have hm : c.mass < b := by
    apply Nat.lt_of_not_ge
    rw [ge_iff_le, ← Nat.ble_eq]
    intro e
    have := (Bool.and_eq_true _ _ |>.mp h).2
    rw [e] at this; contradiction
  clear h
  induction hx with
  | nil => rfl
  | @cons env p n t z _ ih =>
    change p+n+t.mass < b at hm
    change p + b*t.pos = n + b*t.neg at hp
    have e := congrArg (· % b) hp
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p < b by omega), Nat.mod_eq_of_lt (show n < b by omega)] at e
    subst n
    rw [sub_self, zero_add]
    exact ih (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hp)) (by omega)

end


structure Kit where
  K : Type*
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]

scoped instance (k : Kit) : Field k.K := k.field
scoped instance (k : Kit) : LinearOrder k.K := k.order
scoped instance (k : Kit) : IsStrictOrderedRing k.K := k.strict

structure Basis (k : Kit) where
  base : Nat
  env : Nat → k.K

variable (k : Kit) (b : Basis k)


def fork (cut : Nat) (l r : Nat → k.K) (i : Nat) : k.K :=
  cond (Nat.ble i cut) (l i) (r i)

def Spot (c : Pack) (x : k.K) : Prop :=
  ∃ i, c = Pack.spot (b.base^i) ∧ b.env i = x


theorem spot_intro (i : Nat) (x : k.K) (q : Nat)
    (hx : b.env i = x) (hq : q = b.base) : Spot k b (.spot (Nat.pow q i)) x :=
  ⟨i, by rw [hq]; rfl, hx⟩

def Checked (c : Pack) : Prop := c.check b.base = true

theorem checked (c : Pack) (q : Nat) (hq : q = b.base) (hc : c.check q = true) :
    Checked k b c := by subst q; exact hc

end OAI.NumberTheory.RankCircuits.Tropic
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.LinearCert -/
section
section

namespace OAI.NumberTheory.RankCircuits.Tropic

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)


def Good (signed minus : Bool) (x : k.K) : Prop :=
  cond signed (cond minus (x ≤ 0) (0 ≤ x)) (x = 0)

def Cmp (g x y : k.K) : Prop := Growth.Grow g x y


def Promo (minus : Bool) (t x : k.K) : Prop := (Growth.Grow 2 t x) ∧ ¬ Good k true minus x

namespace Lin

variable (b : Basis k)


def Zero (c : Pack) : Prop := Decode b.base b.env c 0

private theorem atSpot {c : Pack} {x : k.K} (h : Spot k b c x) :
    Decode b.base b.env c x := by
  rcases h with ⟨i,rfl,rfl⟩
  exact Decode.spot _

theorem rz (x : k.K) (c : Pack) (h : Spot k b c x) (hx : x = 0) : Zero k b c := by
  subst x; exact atSpot k b h

theorem req (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (e : x = y) : Zero k b (c.plus d.swap) := by
  simpa only [Zero, e, add_neg_cancel] using (atSpot k b hx).plus (atSpot k b hy).swap

theorem radd (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (z : k.K) (f : Pack) (hz : Spot k b f z) (e : x+y = z) :
    Zero k b ((c.plus d).plus f.swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).plus (atSpot k b hy)).plus (atSpot k b hz).swap

theorem rscale (x : k.K) (c : Pack) (hx : Spot k b c x) (y : k.K) (d : Pack)
    (hy : Spot k b d y) (n m : Nat) (e : n • x = m • y) :
    Zero k b ((c.times n).plus (d.times m).swap) := by
  simpa only [Zero, e, add_neg_cancel]
    using ((atSpot k b hx).times n).plus ((atSpot k b hy).times m).swap

theorem rzNeg (c : Pack) (h : Zero k b c) : Zero k b c.swap := by
  simpa only [Zero, neg_zero] using Decode.swap h

theorem rzTimes (c : Pack) (h : Zero k b c) (n : Nat) : Zero k b (c.times n) := by
  simpa [Zero] using Decode.times h n

theorem rzPlus (c : Pack) (h : Zero k b c) (d : Pack) (g : Zero k b d) :
    Zero k b (c.plus d) := by
  simpa only [Zero, add_zero] using Decode.plus h g

variable (signed : Bool) (t : k.K)


def Ok (x : k.K) : Prop := Good k signed false x ∨ Growth.Much 2 x t

def NN (c : Pack) : Prop := ∃ x : k.K, Decode b.base b.env c x ∧ Ok k signed t x

theorem ofZero (c : Pack) (h : Zero k b c) : NN k b signed t c :=
  ⟨0,h,Or.inl (by cases signed <;> simp [Good])⟩

private theorem mixed {x y : k.K} (hx : Good k signed false x) (hy : Growth.Much 2 y t) :
    Ok k signed t (x+y) := by
  cases signed with
  | false =>
    change x = 0 at hx
    rw [hx, zero_add]
    exact Or.inr hy
  | true =>
    change 0 ≤ x at hx
    rcases le_total 0 (x+y) with h | h
    · exact Or.inl h
    · have : |x+y| ≤ |y| := by
        rw [abs_of_nonpos h]
        exact (neg_le_neg (le_add_of_nonneg_left hx)).trans (neg_le_abs _)
      exact Or.inr ((Grow.of_abs_le this).trans_much hy)

theorem plus (c : Pack) (h : NN k b signed t c) (d : Pack) (g : NN k b signed t d) :
    NN k b signed t (c.plus d) := by
  obtain ⟨x,ex,hx⟩ := h
  obtain ⟨y,ey,hy⟩ := g
  refine ⟨x+y,ex.plus ey,?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    cases signed with
    | false =>
      change x = 0 at hx; change y = 0 at hy
      show x+y = 0; rw [hx, hy, add_zero]
    | true => exact add_nonneg hx hy
  · exact mixed k signed t hx hy
  · rw [add_comm]
    exact mixed k signed t hy hx
  · exact Or.inr (hx.add hy)

theorem times (c : Pack) (h : NN k b signed t c) (n : Nat) :
    NN k b signed t (c.times n) := by
  obtain ⟨x,e,hx⟩ := h
  refine ⟨n • x,e.times n,?_⟩
  rcases hx with hx | hx
  · left
    cases signed with
    | false =>
      change x = 0 at hx
      show n • x = 0; simp [hx]
    | true =>
      show 0 ≤ n • x; rw [nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hx
  · exact Or.inr ((Grow.nsmul x n).trans_much hx)

variable (minus : Bool)

private theorem good_iff (x : k.K) :
    Good k signed minus x ↔ Good k signed false (cond minus (-x) x) := by
  cases signed <;> cases minus <;> simp [Good]

private theorem ofSpot (x : k.K) (c : Pack) (h : Spot k b c x) :
    Decode b.base b.env (cond minus c.swap c) (cond minus (-x) x) := by
  cases minus with
  | false => exact atSpot k b h
  | true => exact (atSpot k b h).swap

theorem ofGood (x : k.K) (c : Pack) (h : Spot k b c x) (hx : Good k signed minus x) :
    NN k b signed t (cond minus c.swap c) :=
  ⟨_,ofSpot k b minus x c h,Or.inl ((good_iff k signed minus x).mp hx)⟩

theorem ofSmall (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Cmp k 2 t x) :
    NN k b signed t (cond minus c.swap c) := by
  have g : Growth.Grow 2 (cond minus (-x) x) x := Grow.of_abs_le (by cases minus <;> simp)
  exact ⟨_,ofSpot k b minus x c h,Or.inr (g.trans_much hx)⟩

theorem ofNotPromo (x : k.K) (c : Pack) (h : Spot k b c x) (hx : ¬ Promo k minus t x) :
    NN k b true t (cond minus c.swap c) := by
  by_cases g : Good k true minus x
  · exact ofGood k b true t minus x c h g
  · exact ofSmall k b true t minus x c h (fun e => hx ⟨e,g⟩)

private theorem ok_elim (n : Nat) (hx : ¬ Good k signed minus t) :
    ¬ Ok k signed t ((n+1) • cond minus (-t) t) := by
  let x := cond minus (-t) t
  have h : ¬ Good k signed false x := (good_iff k signed minus t).not.mp hx
  have c : (1 : k.K) ≤ ((n+1 : Nat) : k.K) := by simp
  have p := zero_lt_one.trans_le c
  show ¬ Ok k signed t ((n+1) • x)
  rw [nsmul_eq_mul]
  intro g
  rcases g with g | g
  · apply h
    cases signed with
    | false => exact (mul_eq_zero.mp g).resolve_left p.ne'
    | true => exact nonneg_of_mul_nonneg_right g p
  · apply g
    apply Grow.of_abs_le
    have : |t| = |x| := by cases minus <;> simp [x]
    rw [this, abs_mul, abs_of_pos p]
    exact le_mul_of_one_le_left (abs_nonneg x) c



theorem finish (c : Pack) (h : Spot k b c t)
    (d : Pack) (g : NN k b signed t d) (n : Nat)
    (check : Checked k b (d.plus (((cond minus c.swap c).times (n+1)).swap)))
    (hx : ¬ Good k signed minus t) : False := by
  obtain ⟨x,e,good⟩ := g
  have z := (e.plus (((ofSpot k b minus t c h).times (n+1)).swap)).eq_zero check
  rw [← sub_eq_add_neg, sub_eq_zero] at z
  exact ok_elim k signed t minus n hx (z ▸ good)

end Lin
end OAI.NumberTheory.RankCircuits.Tropic
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.MagCert -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tropic.Mag

open OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K]


def unitOf (x : K) : Kˣ := by
  classical
  exact if h : x = 0 then 1 else Units.mk0 x h

private theorem unitOf_val {x : K} (h : x ≠ 0) : (unitOf x : K) = x := by
  rw [unitOf, dite_eq_right h]
  rfl

variable (k : Kit)


def Mark (G g : k.K) : Prop := Growth.Grow G (scale g) 1

def join (g h : k.K) : k.K := if scale g ≤ scale h then h else g

theorem rootMark (G : k.K) : Mark k G G := Grow.scale_self _

theorem twoMark (G : k.K) : Mark k G 2 := (Grow.scale_self 2).weaken

private theorem viaLe {G g h : k.K} (m : Mark k G h) (l : scale g ≤ scale h) :
    Mark k G g :=
  (Grow.of_abs_le (by simpa only [abs_of_pos (scale_pos (K := k.K) _)] using l)).trans m

theorem leftMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G g := by
  apply viaLe k m
  unfold join; split
  · assumption
  · exact le_rfl

theorem rightMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G h := by
  apply viaLe k m
  unfold join; split
  · exact le_rfl
  · exact le_of_not_ge ‹_›


def Out (G g : k.K) : Prop := g ≠ G

theorem joinOut (G g h : k.K) (l : Out k G g) (r : Out k G h) : Out k G (join k g h) := by
  unfold join; split <;> assumption

theorem finish (G : k.K) (p : Out k G G) : False := p rfl

variable (b : Basis k)

def Val (c : Pack) (x : k.K) : Prop :=
  ∃ u : k.Kˣ, (u : k.K) = x ∧
    Decode b.base (fun i => Additive.ofMul (unitOf (b.env i))) c (Additive.ofMul u)

section
variable {c d : Pack} {x y : k.K}

private theorem spotVal (h : Spot k b c x) (nz : x ≠ 0) : Val k b c x := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨_,unitOf_val nz,Decode.spot _⟩

variable {k b}

private theorem Val.one : Val k b Pack.zero 1 := ⟨1,rfl,.nil _⟩

private theorem Val.mul (p : Val k b c x) (q : Val k b d y) :
    Val k b (c.plus d) (x*y) := by
  obtain ⟨u,rfl,h⟩ := p; obtain ⟨v,rfl,g⟩ := q
  exact ⟨u*v,rfl,h.plus g⟩

private theorem Val.inv (p : Val k b c x) : Val k b c.swap x⁻¹ := by
  obtain ⟨u,rfl,h⟩ := p
  exact ⟨u⁻¹,Units.val_inv_eq_inv_val _,h.swap⟩

private theorem Val.pow (p : Val k b c x) (n : Nat) : Val k b (c.times n) (x^n) := by
  obtain ⟨u,rfl,h⟩ := p
  exact ⟨u^n,Units.val_pow_eq_pow_val _ _,h.times n⟩

private theorem Val.eq_one (p : Val k b c x) (check : Checked k b c) : x = 1 := by
  obtain ⟨u,rfl,h⟩ := p
  have : u = 1 := Additive.ofMul.injective (h.eq_zero check)
  rw [this]; rfl

end


def UnitEq (c : Pack) : Prop := Val k b c 1

theorem ofOne (c : Pack) (h : Spot k b c 1) : UnitEq k b c :=
  spotVal k b h one_ne_zero

theorem ofMul (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y)
    (z : k.K) (e : Pack) (hz : Spot k b e z) (h : x*y = z) (nz : z ≠ 0) :
    UnitEq k b ((c.plus d).plus e.swap) := by
  subst z
  obtain ⟨xn,yn⟩ := mul_ne_zero_iff.mp nz
  simpa only [UnitEq, mul_inv_cancel₀ nz]
    using ((spotVal k b hx xn).mul (spotVal k b hy yn)).mul (spotVal k b hz nz).inv

theorem ofInv (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : x⁻¹ = y) (nz : x ≠ 0) :
    UnitEq k b (c.plus d) := by
  subst y
  simpa only [UnitEq, mul_inv_cancel₀ nz]
    using (spotVal k b hx nz).mul (spotVal k b hy (inv_ne_zero nz))

theorem ofPow (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (n : Nat) (h : x^n = y) (nz : x ≠ 0) :
    UnitEq k b ((c.times n).plus d.swap) := by
  subst y
  have ny := pow_ne_zero n nz
  simpa only [UnitEq, mul_inv_cancel₀ ny]
    using ((spotVal k b hx nz).pow n).mul (spotVal k b hy ny).inv

theorem negUnit (c : Pack) (h : UnitEq k b c) : UnitEq k b c.swap := by
  simpa only [UnitEq, inv_one] using Val.inv h

variable (G : k.K)


def LB (c : Pack) : Prop := ∃ x : k.K, Val k b c x ∧ Growth.Grow G 1 x

theorem ofUnit (c : Pack) (h : UnitEq k b c) : LB k b G c :=
  ⟨_,h,.rfl⟩

theorem zero : LB k b G Pack.zero := ofUnit k b G _ Val.one

theorem plus (c : Pack) (p : LB k b G c) (d : Pack) (q : LB k b G d) :
    LB k b G (c.plus d) := by
  obtain ⟨x,hx,h⟩ := p; obtain ⟨y,hy,g⟩ := q
  exact ⟨_,hx.mul hy,by simpa using h.mul g⟩

theorem times (c : Pack) (p : LB k b G c) (n : Nat) : LB k b G (c.times n) := by
  obtain ⟨x,hx,h⟩ := p
  exact ⟨_,hx.pow n,by simpa using h.pow n⟩

theorem scaleLB (g : k.K) (c : Pack) (hc : Spot k b c (scale g)) : LB k b G c := by
  refine ⟨_,spotVal k b hc (scale_pos g).ne',.of_abs_le ?_⟩
  rw [abs_one, abs_of_pos (scale_pos _)]
  exact one_le_two.trans (two_le_scale g)

theorem marked (g : k.K) (c : Pack) (hc : Spot k b c (scale g)) (m : Mark k G g) :
    LB k b G c.swap := by
  have nz := (scale_pos g).ne'
  refine ⟨_,(spotVal k b hc nz).inv,?_⟩
  simpa [mul_inv_cancel₀ nz] using Grow.mul m (Grow.refl (scale g)⁻¹)

private theorem ofGrow {x y : k.K} {c d : Pack} (hx : Spot k b c x)
    (hy : Spot k b d y) (h : Growth.Grow G x y) (nz : x ≠ 0) : LB k b G (d.plus c.swap) :=
  ⟨_,(spotVal k b hy (h.nonzero nz)).mul (spotVal k b hx nz).inv,
    by simpa [mul_inv_cancel₀ nz] using h.mul (Grow.refl x⁻¹)⟩

theorem weak (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : Cmp k g x y) (nz : x ≠ 0)
    (m : Mark k G g) : LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (Grow.mono_scale h m) nz

theorem strong (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0) :
    LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (.of_abs_le (Much.abs_lt h).le) nz


private theorem upper {c d : Pack} {x : k.K} (hx : Val k b c x)
    (l : LB k b G d) (check : Checked k b (c.plus d)) : Growth.Grow G x 1 := by
  obtain ⟨_,hy,h⟩ := l
  simpa only [mul_one, (hx.mul hy).eq_one check] using (Grow.refl x).mul h

theorem forceMark (g : k.K) (c : Pack) (hc : Spot k b c (scale g))
    (d : Pack) (l : LB k b G d) (check : Checked k b (c.plus d)) : Mark k G g :=
  upper k b G (spotVal k b hc (scale_pos _).ne') l check

theorem forceOut (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0)
    (e : Pack) (l : LB k b G e) (check : Checked k b ((d.plus c.swap).plus e)) :
    Out k G g := by
  intro he; subst g
  apply h
  have v := (spotVal k b hy (Much.nonzero h)).mul (spotVal k b hx nz).inv
  unfold Cmp
  simpa [mul_assoc, inv_mul_cancel₀ nz] using (upper k b G v l check).mul (Grow.refl x)

end OAI.NumberTheory.RankCircuits.Tropic.Mag
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.Steps -/
section
section

namespace OAI.NumberTheory.RankCircuits.Tropic.Step

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)


def zero : k.K := 0
def one : k.K := 1
def two : k.K := 2
def cost (g : k.K) := scale g

variable (x y z : k.K)

theorem sign_cover : ¬ 0 ≤ x → x ≤ 0 := le_of_not_ge

theorem sign_zero : 0 ≤ x → x ≤ 0 → x = 0 := fun h g => le_antisymm g h

theorem of_zero (m : Bool) : x = 0 → Good k true m x := by
  intro h; rw [h]; cases m <;> exact le_rfl

theorem pos_one : ¬ (1:k.K) ≤ 0 := not_le.mpr zero_lt_one

theorem prod_links (h : x*y = z) : z = 0 ↔ x = 0 ∨ y = 0 :=
  h ▸ mul_eq_zero

theorem prod_left (h : x*y = z) : x = 0 → z = 0 :=
  fun e => (prod_links k x y z h).mpr (.inl e)

theorem prod_right (h : x*y = z) : y = 0 → z = 0 :=
  fun e => (prod_links k x y z h).mpr (.inr e)

theorem prod_nz (h : x*y = z) : ¬ x = 0 → ¬ y = 0 → ¬ z = 0 := by
  rw [← h]; exact mul_ne_zero

theorem prod_sign (h : x*y = z) (m n : Bool) :
    Good k true m x → Good k true n y → Good k true (m ^^ n) z := by
  rw [← h]; cases m <;> cases n
  · exact mul_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos

theorem square (h : x*x = y) : 0 ≤ y := h ▸ mul_self_nonneg _

theorem inv_good (h : x⁻¹ = y) (s m : Bool) : Good k s m y ↔ Good k s m x := by
  rw [← h]
  cases s with
  | false => exact inv_eq_zero
  | true =>
    cases m
    · exact inv_nonneg
    · exact inv_nonpos

theorem pow_zero_link (n : Nat) (h : x^(n+1) = y) : y = 0 ↔ x = 0 := by
  rw [← h]; exact pow_eq_zero_iff (Nat.succ_ne_zero _)

theorem pow_even (n : Nat) (h : x^(n+n) = y) : 0 ≤ y :=
  h ▸ Even.pow_nonneg ⟨n,rfl⟩ _

theorem pow_odd (n : Nat) (h : x^(2*n+1) = y) (m : Bool) :
    Good k true m y ↔ Good k true m x := by
  rw [← h]
  have o : Odd (2*n+1) := ⟨n,rfl⟩
  cases m
  · exact o.pow_nonneg_iff
  · exact o.pow_nonpos_iff

theorem cmp_z (g x y : k.K) (h : ¬ Cmp k g x y) : ¬ x = 0 := Much.nonzero h

theorem cmp_link (g x y : k.K) (h : Cmp k g x y) : ¬ x = 0 → ¬ y = 0 := Grow.nonzero h

theorem promo_cmp (m : Bool) (p : Promo k m x y) : Cmp k 2 x y := p.1

theorem promo_sign (m : Bool) (p : Promo k m x y) : ¬ Good k true m y := p.2

theorem promo_intro (m : Bool) : Cmp k 2 x y → ¬ Good k true m y → Promo k m x y :=
  fun p q => ⟨p,q⟩

theorem cost_pos : ¬ cost k x ≤ 0 := not_le.mpr (scale_pos _)

theorem cost_lb : Cmp k 2 x (cost k x) :=
  Grow.of_abs_le (by rw [cost, abs_of_pos (scale_pos x)]; exact le_max_right _ _)

theorem cost_ub : ¬ Cmp k 2 (cost k x) 1 → Cmp k 2 (cost k x) x := by
  intro h
  rcases le_total |x| 2 with h' | h'
  · exfalso; apply h
    have : cost k x = scale 2 := by simp [cost, scale, max_eq_left h']
    rw [this]
    exact Grow.scale_self _
  · exact Grow.of_abs_le (by simp [cost, scale, max_eq_right h'])

end OAI.NumberTheory.RankCircuits.Tropic.Step
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Trop.Operations -/
section
section

namespace OAI.NumberTheory.RankCircuits.Tropic.Op

open OAI.NumberTheory.RankCircuits.Growth

abbrev Strict (K : Type*) [Field K] [LinearOrder K] := IsStrictOrderedRing K

variable (k : Kit)


abbrev add : k.K → k.K → k.K := HAdd.hAdd
abbrev sub : k.K → k.K → k.K := HSub.hSub
abbrev neg : k.K → k.K := Neg.neg
abbrev mul : k.K → k.K → k.K := HMul.hMul
abbrev inv : k.K → k.K := Inv.inv
abbrev div : k.K → k.K → k.K := HDiv.hDiv
abbrev pow : k.K → Nat → k.K := HPow.hPow
abbrev zpow : k.K → Int → k.K := HPow.hPow
abbrev sup : k.K → k.K → k.K := max
abbrev inf : k.K → k.K → k.K := min
abbrev absolute : k.K → k.K := abs
abbrev natCast : Nat → k.K := Nat.cast
abbrev natural (p : Nat) : k.K := OfNat.ofNat (p+2)
abbrev zero : k.K := 0
abbrev one : k.K := 1
abbrev nsmul : Nat → k.K → k.K := HSMul.hSMul

abbrev le : k.K → k.K → Prop := LE.le
abbrev lt : k.K → k.K → Prop := LT.lt
abbrev ge : k.K → k.K → Prop := GE.ge
abbrev gt : k.K → k.K → Prop := GT.gt
abbrev cmp : k.K → k.K → k.K → Prop := Grow

variable (x y : k.K)

theorem subRow : (x-y) + y = x := sub_add_cancel _ _
theorem negRow : -x + x = 0 := neg_add_cancel _
theorem divRow : x * y⁻¹ = x/y := (div_eq_mul_inv _ _).symm
theorem absRow : |x| = max x (-x) := rfl

theorem powZero : x^(0:Nat) = 1 := pow_zero _
theorem powOne : x^(1:Nat) = x := pow_one _
theorem powSplit (m n : Nat) : x^m * x^n = x^(m+n) := (pow_add _ _ _).symm

theorem zpowNat (n : Nat) : x^(Int.ofNat n) = x^n := zpow_natCast _ _
theorem zpowNeg (n : Nat) : x^(Int.negSucc n) = (x^(n+1))⁻¹ := zpow_negSucc _ _

theorem powTwo : x*x = x^(2:Nat) := (pow_two _).symm


theorem castRow (n : Nat) : (1:Nat) • (n:k.K) = n • (1:k.K) := by
  simp [nsmul_eq_mul]

theorem oneRow : (1:Nat) • (1:k.K) = (1:Nat) • (1:k.K) := rfl

theorem zeroRow : (1:Nat) • (0:k.K) = (0:Nat) • (1:k.K) := by simp

theorem nsmulRow (n : Nat) : (1:Nat) • (n • x) = n • x := one_nsmul _

theorem scalePos (n m : Nat) (h : (n+1) • x = (m+1) • (1:k.K)) : ¬ x ≤ 0 := by
  intro hx
  simp only [nsmul_eq_mul, mul_one] at h
  have : (((m+1:Nat):k.K)) ≤ 0 :=
    h ▸ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hx
  exact not_le.mpr (Nat.cast_pos.mpr (Nat.succ_pos _)) this

theorem scaleZero (n : Nat) (h : (n+1) • x = (0:Nat) • (1:k.K)) : x = 0 := by
  rw [zero_nsmul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))

theorem aliasEq (h : x = y) : (1:Nat) • x = (1:Nat) • y := by rw [h]

theorem scaleMul (z : k.K) (n m : Nat) (e : x*y = z)
    (h : n • x = m • (1:k.K)) : n • z = m • y := by
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  rw [nsmul_eq_mul, nsmul_eq_mul, ← e, ← mul_assoc, h]

theorem flipMul (z : k.K) (e : x*y = z) : y*x = z := (mul_comm ..).trans e

theorem chain (n m p q : Nat) (e : n • x = m • y)
    (h : p • y = q • (1:k.K)) : (n*p) • x = (m*q) • (1:k.K) := by
  simp only [nsmul_eq_mul, Nat.cast_mul, mul_one] at *
  rw [mul_comm (n:k.K), mul_assoc, e, mul_left_comm (p:k.K), h]

theorem scaleInv (n m : Nat) (h : (n+1) • x = (m+1) • (1:k.K)) :
    (m+1) • x⁻¹ = (n+1) • (1:k.K) := by
  have p := lt_of_not_ge (scalePos k x n m h)
  rw [nsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  rw [nsmul_eq_mul, nsmul_eq_mul, ← h, mul_assoc, mul_inv_cancel₀ p.ne']

theorem invZero (h : x = 0) : (1:Nat) • x⁻¹ = (0:Nat) • (1:k.K) := by
  simp [h]


theorem eqSub : (x = y) ↔ x-y = 0 := sub_eq_zero.symm
theorem eqZero : ((0:k.K) = x) ↔ x = 0 := eq_comm

theorem leSub : x ≤ y ↔ x-y ≤ 0 := sub_nonpos.symm

theorem ltNot : x < y ↔ ¬ y ≤ x := not_le.symm


theorem maxX : 0 ≤ max x y - x := sub_nonneg.mpr (le_max_left ..)
theorem maxY : 0 ≤ max x y - y := sub_nonneg.mpr (le_max_right ..)
theorem minX : 0 ≤ x - min x y := sub_nonneg.mpr (min_le_left ..)
theorem minY : 0 ≤ y - min x y := sub_nonneg.mpr (min_le_right ..)
theorem maxComp (h : max x y - x ≠ 0) : max x y - y = 0 := by
  rcases le_total x y with g | g
  · rw [max_eq_right g, sub_self]
  · rw [max_eq_left g, sub_self] at h; exact (h rfl).elim
theorem minComp (h : x - min x y ≠ 0) : y - min x y = 0 := by
  rcases le_total y x with g | g
  · rw [min_eq_right g, sub_self]
  · rw [min_eq_left g, sub_self] at h; exact (h rfl).elim

variable (p q : Prop)
theorem orElim (h : p ∨ q) (n : ¬p) : q := h.resolve_left n

theorem impLeft (h : ¬p) : p → q := fun x => (h x).elim
theorem impRight (h : q) : p → q := fun _ => h
theorem impApp (h : p → q) (x : p) : q := h x

theorem iffPos (h : p) (g : q) : p ↔ q := ⟨fun _ => g,fun _ => h⟩
theorem iffNeg (h : ¬p) (g : ¬q) : p ↔ q := ⟨impLeft p q h,impLeft q p g⟩

end OAI.NumberTheory.RankCircuits.Tropic.Op
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Mist.Parser -/
section
public noncomputable def OAI.NumberTheory.RankCircuits.Mist.kit : OAI.NumberTheory.RankCircuits.Tropic.Kit := {K := ℝ}
end

/- @MOD OAI.NumberTheory.RankCircuits.Mist.Rules -/
section
section

namespace OAI.NumberTheory.RankCircuits.Mist

open Real (log)

lemma powFacts (x : ℝ) (n : ℕ) :
    (x ^ n = 0 ↔ x = 0 ∧ n ≠ 0) ∧
    (0 ≤ x → 0 ≤ x^n) ∧
    (n = 0 → x^n = 1) ∧
    log (x ^ n) = n * log x :=
  ⟨pow_eq_zero_iff', fun h => pow_nonneg h _, by simp +contextual, Real.log_pow ..⟩

lemma normNonneg {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg _

section Nat

variable (x y : ℕ)

lemma nnonneg : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
lemma nadd : ((x+y : ℕ):ℝ) = x+y := Nat.cast_add _ _
lemma nmul : ((x*y : ℕ):ℝ) = x*y := Nat.cast_mul _ _
lemma npow : ((x^y : ℕ):ℝ) = (x:ℝ)^y := Nat.cast_pow _ _

end Nat

section Int

variable (x y : ℤ)

lemma inat (n : ℕ) : ((n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _
lemma inum (n : ℕ) : ((OfNat.ofNat n:ℤ) : ℝ) = (n:ℝ) := Int.cast_natCast _
lemma iadd : ((x+y : ℤ):ℝ) = x+y := Int.cast_add _ _
lemma imul : ((x*y : ℤ):ℝ) = x*y := Int.cast_mul _ _
lemma ipow (n : ℕ) : ((x^n : ℤ):ℝ) = (x:ℝ)^n := Int.cast_pow _ _
lemma ineg : ((-x : ℤ):ℝ) = -(x:ℝ) := Int.cast_neg _
lemma isub : ((x-y : ℤ):ℝ) = x-y := Int.cast_sub _ _

end Int

end OAI.NumberTheory.RankCircuits.Mist
end
end

/- @MOD OAI.NumberTheory.RankCircuits.Mist.Absolute -/
section
section

namespace OAI.NumberTheory.RankCircuits.Mist

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)

class Ultra : Prop where
  na : IsNonarchimedean v

namespace Abs

lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩
lemma zero : v 0 = 0 := map_zero _
lemma one : v 1 = 1 := map_one _
lemma neg : v (-x) = v x := v.map_neg _
lemma mul : v (x*y) = v x * v y := map_mul _ _ _
lemma div : v (x/y) = v x / v y := map_div₀ _ _ _
lemma inv : v x⁻¹ = (v x)⁻¹ := map_inv₀ _ _
lemma pow (n : ℕ) : v (x^n) = v x ^ n := map_pow _ _ _
lemma zpow (n : ℤ) : v (x^n) = v x ^ n := map_zpow₀ _ _ _

end Abs

namespace Ultra

variable [Ultra v]

lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)
lemma int (n : ℤ) : v (n:K) ≤ 1 := na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n

lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩

lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)

end Ultra
end OAI.NumberTheory.RankCircuits.Mist
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Kronecker -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Kron

abbrev Values := ℕ → ℕ
abbrev Weight := Values → ℕ



def step (w : Weight) (j : ℕ) (r : Values) : Values := fun i =>
  cond (Nat.beq j i) (Nat.add (w r) 1) (r i)

def row (w : Weight) (j : ℕ) : Values := Nat.rec (fun _ => 1) (step w) j

theorem row_succ (w : Weight) (j i : ℕ) :
    row w (j+1) i = if j = i then w (row w j) + 1 else row w j i := by
  change cond (Nat.beq j i) (w (row w j) + 1) (row w j i) = _
  simp [Bool.cond_eq_ite]

structure Ops where
  Ty : Type
  num : ℕ → Ty
  neg : Ty → Ty
  add : Ty → Ty → Ty
  mul : Ty → Ty → Ty
  cost : Ty → Weight
  test : Ty → Values → Bool

def Ops.diff (o : Ops) (a b : o.Ty) := o.add a (o.neg b)

def Ops.check (o : Ops) (n : ℕ) (a b : o.Ty) : Bool :=
  let c := o.diff a b
  o.test c (row (o.cost c) n)


structure Model (R : Type*) [CommRing R] (n : ℕ) (o : Ops) where
  rep : R → o.Ty → Prop
  num (k : ℕ) : rep k (o.num k)
  neg (x a) : rep x a → rep (-x) (o.neg a)
  add (x a y b) : rep x a → rep y b → rep (x+y) (o.add a b)
  mul (x a y b) : rep x a → rep y b → rep (x*y) (o.mul a b)
  sound {x a} (h : rep x a) (w : Weight) (hw : ∀ r, o.cost a r ≤ w r)
    (ht : o.test a (row w n) = true) : x = 0

variable {R : Type*} [CommRing R] {n : ℕ} {o : Ops}


inductive Bin
| one
| twice (b : Bin)
| plus (b : Bin)

def Bin.val (b : Bin) : ℕ :=
  Bin.rec 1 (fun _ k => Nat.add k k) (fun _ k => Nat.add (Nat.add k k) 1) b

def Ops.pow (o : Ops) (a : o.Ty) (b : Bin) : o.Ty :=
  Bin.rec a (fun _ p => o.mul p p) (fun _ p => o.mul (o.mul p p) a) b

namespace Model
variable (m : Model R n o)

theorem pow (x a) (b : Bin) (h : m.rep x a) :
    m.rep (x ^ b.val) (o.pow a b) := by
  induction b with
  | one =>
    change m.rep (x ^ 1) a
    simpa
  | twice b ih =>
    change m.rep (x ^ (b.val + b.val)) _
    rw [pow_add]
    exact m.mul _ _ _ _ ih ih
  | plus b ih =>
    change m.rep (x ^ (b.val + b.val + 1)) _
    rw [pow_succ, pow_add]
    exact m.mul _ _ _ _ (m.mul _ _ _ _ ih ih) h

theorem zero : m.rep 0 (o.num 0) := by simpa using m.num 0
theorem one  : m.rep 1 (o.num 1) := by simpa using m.num 1

theorem powZ (x : R) : m.rep (x ^ 0) (o.num 1) := by simpa using m.one

theorem sub (x a y b) (hx : m.rep x a) (hy : m.rep y b) :
    m.rep (x - y) (o.diff a b) := by
  rw [sub_eq_add_neg]
  exact m.add _ _ _ _ hx (m.neg _ _ hy)

theorem finish (x a y b) (hx : m.rep x a) (hy : m.rep y b)
    (pass : o.check n a b = true) : x = y :=
  sub_eq_zero.mp (m.sound (m.sub _ _ _ _ hx hy) _ (fun _ => le_rfl) pass)

end Model





open MvPolynomial AddMonoidAlgebra
abbrev U := MvPolynomial ℕ ℤ

def Small (p : U) (k : ℕ) := ∀ m, (p.coeff m).natAbs ≤ k
def Cost (p : U) (c : ℕ) :=
  ∀ {g k}, Small g k → Small (p*g) (c*k)

private theorem coeff_k (k : ℕ) (g : U) (m) :
    ((k : U) * g).coeff m = k * g.coeff m := by
  simpa using coeff_C_mul m (k:ℤ) g

namespace Cost
variable {p q : U} {c d : ℕ}

private theorem nat (c : ℕ) : Cost c c := by
  intro g k h m
  rw [coeff_k, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (h m)

private theorem var (i : ℕ) : Cost (X i) 1 := by
  intro g k h m
  rw [one_mul, coeff_X_mul']
  split
  · exact h _
  · simp

private theorem neg (hp : Cost p c) : Cost (-p) c := by
  intro g k h m
  rw [neg_mul, coeff_neg, Int.natAbs_neg]
  exact hp h m

private theorem add (hp : Cost p c) (hq : Cost q d) :
    Cost (p+q) (c+d) := by
  intro g k h m
  rw [add_mul, add_mul, coeff_add]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hp h m) (hq h m))

private theorem mul (hp : Cost p c) (hq : Cost q d) :
    Cost (p*q) (c*d) := by
  intro g k h
  rw [mul_assoc, mul_assoc]
  exact hp (hq h)

private theorem small (hp : Cost p c) : Small p c := by
  have hu : Small 1 1 := by intro m; rw [coeff_one]; split <;> simp
  simpa using hp hu

private theorem peel (hp : Cost p c) {B i : ℕ}
    (hB : c < B) (h : (X i:U) - (B:U) ∣ p) : p = 0 := by
  obtain ⟨g,rfl⟩ := h
  suffices gz : g = 0 by rw [gz, mul_zero]
  ext m
  rw [coeff_zero]
  induction hm : (m i) using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    have prev : (X i * g).coeff m = 0 := by
      rw [coeff_X_mul']
      split
      · rename_i hi
        rw [Finsupp.mem_support_iff, hm] at hi
        exact ih (k-1) (by omega) _ (by simp [hm])
      · rfl
    have ht := hp.small m
    rw [sub_mul, coeff_sub, prev, coeff_k, zero_sub, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_natCast] at ht
    by_contra hn
    have hp' : 1 ≤ (g.coeff m).natAbs := Int.natAbs_pos.mpr hn
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ hp').trans ht)) hB

end Cost



structure Triple where
  cost : Weight
  pos : Weight
  neg : Weight

abbrev basic : Ops where
  Ty := Triple
  num k := ⟨fun _ => k, fun _ => k, fun _ => 0⟩
  neg a := ⟨a.cost, a.neg, a.pos⟩
  add a b := ⟨fun r => Nat.add (a.cost r) (b.cost r),
    fun r => Nat.add (a.pos r) (b.pos r),
    fun r => Nat.add (a.neg r) (b.neg r)⟩
  mul a b := ⟨fun r => Nat.mul (a.cost r) (b.cost r),
    fun r => Nat.add (Nat.mul (a.pos r) (b.pos r)) (Nat.mul (a.neg r) (b.neg r)),
    fun r => Nat.add (Nat.mul (a.pos r) (b.neg r)) (Nat.mul (a.neg r) (b.pos r))⟩
  cost a := a.cost
  test a r := Nat.beq (a.pos r) (a.neg r)

def atom (i : ℕ) : Triple := ⟨fun r => r i, fun r => r i, fun _ => 0⟩

variable (n) (xs : ℕ → R)

def realized (x : R) (a : Triple) : Prop :=
  ∀ w : Weight, ∃ p : ℕ → U,
    aeval xs (p 0) = x ∧
    p n = a.pos (row w n) - a.neg (row w n) ∧
    (∀ j, Cost (p j) (a.cost (row w j))) ∧
    (∀ j, (X j:U) - (↑(w (row w j) + 1) : U) ∣ p j - p (j+1))

def interpret : Model R n basic where
  rep := realized n xs
  num k w := by
    refine ⟨fun _ => k, map_natCast _ _, ?_, fun _ => Cost.nat _, ?_⟩
    · change (k:U) = _ - ↑(0:ℕ)
      rw [Nat.cast_zero, sub_zero]
    · simp
  neg x a hx w := by
    obtain ⟨p,b,t,c,d⟩ := hx w
    refine ⟨fun j => -p j, by rw [map_neg, b], ?_, fun j => Cost.neg (c j), fun j => ?_⟩
    · dsimp only
      rw [t, neg_sub]
    · dsimp only
      rw [neg_sub_neg, ← neg_sub (p j), dvd_neg]
      exact d j
  add x a y b hx hy w := by
    obtain ⟨p,bp,tp,cp,dp⟩ := hx w
    obtain ⟨q,bq,tq,cq,dq⟩ := hy w
    refine ⟨fun j => p j + q j, by rw [map_add, bp, bq], ?_,
      fun j => Cost.add (cp j) (cq j), fun j => ?_⟩
    · dsimp only
      rw [tp,tq]
      simp only [Nat.add_eq, Nat.cast_add]
      ring
    · rw [add_sub_add_comm]
      exact dvd_add (dp j) (dq j)
  mul x a y b hx hy w := by
    obtain ⟨p,bp,tp,cp,dp⟩ := hx w
    obtain ⟨q,bq,tq,cq,dq⟩ := hy w
    refine ⟨fun j => p j * q j, by rw [map_mul, bp, bq], ?_,
      fun j => Cost.mul (cp j) (cq j), fun j => ?_⟩
    · simp only [tp, tq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
      ring
    · dsimp only
      rw [← sub_add_sub_cancel (p j * q j) (p (j+1) * q j), ← sub_mul, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_left (dp j) _) (dvd_mul_of_dvd_right (dq j) _)
  sound {x a} h w hw ht := by
    obtain ⟨p,b,t,c,d⟩ := h w
    have hn : p n = 0 := by
      rw [t, Nat.eq_of_beq_eq_true ht, sub_self]
    have unify (k) : p k = 0 → p 0 = 0 := by
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hz
        have hd := d k
        rw [hz, sub_zero] at hd
        exact ih (Cost.peel (c k) (Nat.lt_succ_of_le (hw _)) hd)
    rw [← b, unify n hn, map_zero]

theorem interpret_atom (i : ℕ) (hi : Nat.ble (Nat.add i 1) n = true) :
    (interpret n xs).rep (xs i) (atom i) := by
  have hin : i < n := Nat.le_of_ble_eq_true hi
  intro w
  have unused (j : ℕ) (hj : j ≤ i) : row w j i = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [row_succ, ite_eq_right (by omega)]
      exact ih (by omega)
  refine ⟨fun j => if i < j then (row w j i : U) else X i, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp
  · simp [atom, hin]
  · change Cost _ (row w j i)
    dsimp only
    split
    · exact Cost.nat _
    · rw [unused _ (by omega)]
      exact Cost.var _
  · dsimp only
    rcases lt_trichotomy i j with h|h|h
    · rw [ite_eq_left h, ite_eq_left (by omega), row_succ, ite_eq_right h.ne', sub_self]
      exact dvd_zero _
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left (by omega), row_succ, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      exact dvd_zero _


def fallback (R : Type*) [CommRing R] (_ : ℕ) : R := 0
def push (R : Type*) (x : R) (s : ℕ → R) (n : ℕ) : R := Nat.casesOn n x s



abbrev Ops.extBy (o : Ops) (d c : o.Ty) : Ops where
  Ty := o.Ty × o.Ty
  num k := (o.num k, o.num 0)
  neg a := (o.neg a.1, o.neg a.2)
  add a b := (o.add a.1 b.1, o.add a.2 b.2)
  mul a b :=
    let carry := o.mul a.2 b.2
    (o.add (o.mul a.1 b.1) (o.mul d carry),
     o.add (o.add (o.mul a.1 b.2) (o.mul a.2 b.1)) (o.mul c carry))
  cost a r := Nat.add (o.cost a.1 r) (o.cost a.2 r)
  test a r := o.test a.1 r && o.test a.2 r

def Ops.lift (o : Ops) (a : o.Ty) := (a, o.num 0)
def Ops.rad (o : Ops) := (o.num 0, o.num 1)

namespace Model
variable {n} (m : Model R n o)
variable (r D : R) (d : o.Ty) (hD : m.rep D d) (C : R) (c : o.Ty) (hC : m.rep C c)
variable (hr : r ^ 2 = D + C * r)

def extend (r D : R) (d : o.Ty) (hD : m.rep D d) (C : R) (c : o.Ty) (hC : m.rep C c)
    (hr : r ^ 2 = D + C * r) : Model R n (o.extBy d c) where
  rep x a := ∃ u v, m.rep u a.1 ∧ m.rep v a.2 ∧ x = u + v * r
  num k := ⟨_,_, m.num k, m.zero, by simp⟩
  neg x a hx := by
    obtain ⟨_,_,u,v,rfl⟩ := hx
    exact ⟨_,_, m.neg _ _ u, m.neg _ _ v, by ring⟩
  add x a y b hx hy := by
    obtain ⟨_,_,u,v,rfl⟩ := hx
    obtain ⟨_,_,u',v',rfl⟩ := hy
    exact ⟨_,_, m.add _ _ _ _ u u', m.add _ _ _ _ v v', by ring⟩
  mul x a y b hx hy := by
    obtain ⟨x,s,u,v,rfl⟩ := hx
    obtain ⟨y,t,u',v',rfl⟩ := hy
    have carry := m.mul _ _ _ _ v v'
    refine ⟨_,_, m.add _ _ _ _ (m.mul _ _ _ _ u u') (m.mul _ _ _ _ hD carry),
      m.add _ _ _ _ (m.add _ _ _ _ (m.mul _ _ _ _ u v') (m.mul _ _ _ _ v u'))
        (m.mul _ _ _ _ hC carry), ?_⟩
    calc
      _ = x*y + (x*t+s*y)*r + s*t*r^2 := by ring
      _ = _ := by rw [hr]; ring
  sound {x a} h w hw ht := by
    obtain ⟨_,_,u,v,rfl⟩ := h
    obtain ⟨t₁,t₂⟩ := Bool.and_eq_true _ _ |>.mp ht
    rw [m.sound u w (fun j => Nat.le_trans (Nat.le_add_right ..) (hw j)) t₁,
        m.sound v w (fun j => Nat.le_trans (Nat.le_add_left ..) (hw j)) t₂]
    simp

theorem lift (x a) (h : m.rep x a) :
    (m.extend r D d hD C c hC hr).rep x (o.lift a) :=
  ⟨_,_, h, m.zero, by simp⟩

theorem rad :
    (m.extend r D d hD C c hC hr).rep r o.rad :=
  ⟨_,_, m.zero, m.one, by simp⟩

end Model


theorem simple (r D : R) (h : r ^ 2 = D) : r ^ 2 = D + 0 * r := by simpa
end Kron
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.WindCore -/
section
section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Wind

variable {R : Type*} [CommRing R]

theorem eqSum (a b : R) (ha : a=0) (hb : b=0) : a+b=0 := by rw [ha,hb,add_zero]
theorem eqScale (a b : R) (hb : b=0) : a*b=0 := by rw [hb,mul_zero]

theorem eqDifference (a b : R) (h : a=b) : a-b=0 := sub_eq_zero.mpr h
theorem neDifference (a b : R) (h : a≠b) : a-b≠0 := sub_ne_zero.mpr h

theorem boom (a b : R) (ha : a=0) (hb : b≠0) (h : b+a=0) : False :=
  hb (by rw [ha,add_zero] at h; exact h)

theorem eqZero : (0:R)=0 := rfl

abbrev castInst (R : Type*) [CommRing R] (n : Nat) : OfNat R n := ⟨n⟩

section
variable [IsDomain R]

theorem neOne : (1:R) ≠ 0 := one_ne_zero
theorem nePow (a : R) (n : Nat) (ha : a≠0) : a^n≠0 := pow_ne_zero n ha
theorem neMul (a b : R) (ha : a≠0) (hb : b≠0) : a*b≠0 := mul_ne_zero ha hb
end

theorem neNat [CharZero R] (n : Nat) : (Nat.add n 1 : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr n.succ_ne_zero


theorem denyL (A B : Prop) (h : ¬(A ∨ B)) : ¬A := fun a => h (.inl a)
theorem denyR (A B : Prop) (h : ¬(A ∨ B)) : ¬B := fun b => h (.inr b)
end Wind
end OAI.NumberTheory.RankCircuits.XL.EC
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Wind -/
section
section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Wind.Laurent
variable {F : Type*} [Field F]

def link (x : F) (i : Int) (t : F) : F := x ^ i * t


theorem nilL (b : F) : 1*b=b := one_mul _
theorem nilR (a : F) : a*1=a := mul_one _

theorem left (x : F) (i : Int) (a b c : F) (h : a*b=c) :
    link x i a * b = link x i c := by unfold link; rw [mul_assoc,h]

theorem right (x : F) (j : Int) (a b c : F) (h : a*b=c) :
    a * link x j b = link x j c := by unfold link; rw [mul_left_comm,h]

theorem both (x : F) (i j : Int) (a b c : F) (h : a*b=c) (hx : x≠0) :
    link x i a * link x j b = link x (i+j) c := by
  unfold link
  rw [mul_mul_mul_comm,h,zpow_add₀ hx]

theorem cancel (x : F) (i : Int) (a b c : F) (h : a*b=c) (hx : x≠0) :
    link x i a * link x (-i) b = c := by
  rw [both x i (-i) _ _ c h hx, add_neg_cancel]
  simp [link]

theorem bothNat (x : F) (i j : Nat) (a b c : F) (h : a*b=c) :
    link x i a * link x j b = link x (↑(i+j : ℕ)) c := by
  unfold link
  rw [mul_mul_mul_comm,h]
  simp only [zpow_natCast, pow_add]

theorem raised (x : F) (i : Int) (a b : F) (n : Nat) (h : a ^ n = b) :
    link x i a ^ n = link x (i*n) b := by
  unfold link
  rw [mul_pow,h,zpow_mul,zpow_natCast]

theorem raisedUnit (n : Nat) : (1:F)^n = 1 := one_pow _


theorem polyMore (x : F) (i : Nat) (a p : F) (h : a=p) :
    link x i a = x^i * p := by simp [link,h]
theorem polyMoreOne (x a p : F) (h : a=p) :
    link x 1 a = x * p := by simp [link,h]
theorem polyLast (x : F) (i : Nat) :
    link x i 1 = x^i := by simp [link]
theorem polyLastOne (x : F) : link x 1 1 = x := by simp [link]
theorem unit : (1:F)=1 := rfl


theorem single (x : F) : x = link x 1 1 := by simp [link]

theorem times (x y a b c : F) (hx : x=a) (hy : y=b) (h : a*b=c) :
    x*y=c := by rw [hx,hy,h]

theorem power (x a : F) (n : Nat) (b : F) (hx : x=a) (h : a^n=b) :
    x^n=b := by rw [hx,h]

theorem zeroth (x : F) : x^0=1 := pow_zero _

theorem pull (x a g b p : F) (hx : x=a) (h : g*b=a) (hp : b=p) :
    x=g*p := by rw [hx, ←hp, h]

theorem plus (x y g p q c : F) (hx : x=g*p) (hy : y=g*q) (h : g * link (p+q) 1 1 = c) :
    x+y=c := by rw [hx,hy,←h, polyLastOne,mul_add]

theorem minus (x y g p q c : F) (hx : x=g*p) (hy : y=g*q) (h : g * link (p-q) 1 1 = c) :
    x-y=c := by rw [hx,hy,←h, polyLastOne,mul_sub]

theorem negate (x a c : F) (hx : x=a) (h : link (-1) 1 1 * a = c) :
    -x=c := by rw [hx,←h, polyLastOne,neg_one_mul]

theorem invert (x a c : F) (hx : x=a) (h : a⁻¹=c) : x⁻¹=c := by rw [hx,h]
theorem invUnit : (1:F)⁻¹=1 := inv_one

theorem invSafe (x : F) (i : Int) (a b c : F) (ha : a⁻¹=b)
    (h : link x (-i) 1 * b = c) :
    (link x i a)⁻¹ = c := by rw [←h]; simp [link,ha,mul_comm]

theorem invNew (x : F) (i : Int) (a b c : F) (ha : a⁻¹=b)
    (h : link x⁻¹ i 1 * b = c) :
    (link x i a)⁻¹ = c := by rw [←h]; simp [link,ha,mul_comm]

theorem divide (x y a b c : F) (hx : x=a) (hy : y⁻¹=b) (h : a*b=c) :
    x/y=c := by rw [div_eq_mul_inv,hx,hy,h]


theorem inverseA (x : F) : x*x⁻¹*x-x = 0 := by simp
theorem inverseB (x : F) : x⁻¹*x*x⁻¹-x⁻¹ = 0 := by simpa only [inv_inv] using inverseA x⁻¹

theorem advance (x c : F) (hn : x≠0) (h : x=c) : c≠0 := h ▸ hn

theorem advanceTail (x : F) (i : Int) (a : F) (h : link x i a ≠ 0) :
    a ≠ 0 := right_ne_zero_of_mul h

theorem safe (x : F) (i : Nat) (a : F) (h : link x (i+1 : Nat) a ≠ 0) :
    x ≠ 0 := by rintro rfl; rw [link,zpow_natCast] at h; simp at h

theorem safeNeg : (-1:F) ≠ 0 := neg_ne_zero.mpr one_ne_zero


theorem skip (x : F) (i : Int) (a p : F) (hx : x≠0) (h : a=0 → p=0) :
    link x i a = 0 → p = 0 :=
  fun ht => h ((mul_eq_zero.mp ht).resolve_left (zpow_ne_zero _ hx))

theorem keep (x : F) (i : Int) (a p : F) (h : a=0 → p=0) :
    link x i a = 0 → x*p = 0 := by
  by_cases hx : x=0
  · simp [hx]
  · exact fun ht => mul_eq_zero_of_right _ (skip x i a p hx h ht)

theorem stop : (1:F)=0 → (1:F)=0 := id

theorem finalEq (x a p : F) (hz : x=0) (hx : x=a) (h : a=0 → p=0) :
    p=0 := h (hx.symm.trans hz)
end Wind.Laurent
end OAI.NumberTheory.RankCircuits.XL.EC
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.EC.Prism -/
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Prism

open Polynomial
variable {F : Type*} [Field F] [CharZero F]
variable {x a b : F} {f g : F → F}

lemma algDiv (h : IsAlgebraic ℚ a) (k : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a/b) := by
  rw [div_eq_mul_inv]; exact h.mul k.inv

lemma algRat (F : Type*) [Field F] [CharZero F] (q : ℚ) : IsAlgebraic ℚ (q : F) := by
  simpa using (isAlgebraic_algebraMap (A := F) q)

lemma algZero (F : Type*) [Field F] [CharZero F] (_ : Unit) : IsAlgebraic ℚ (0 : F) :=
  isAlgebraic_zero
lemma algOne (F : Type*) [Field F] [CharZero F] (_ : Unit) : IsAlgebraic ℚ (1 : F) :=
  isAlgebraic_one

lemma algNum (F : Type*) [Field F] [CharZero F] (n : ℕ) [n.AtLeastTwo] (_ : Unit) :
    IsAlgebraic ℚ (ofNat(n) : F) := by
  simpa using (algRat (F := F) ofNat(n))

def Path (x a : F) (f : F → F) : Prop :=
  ∃ p : Polynomial (algebraicClosure ℚ F), aeval x p = a ∧ ∀ t, aeval t p = f t

theorem transfer (hx : Transcendental ℚ x) (e : a = b)
    (h : Path x a f) (k : Path x b g) : ∀ t, f t = g t := by
  obtain ⟨p,rfl,f⟩ := h
  obtain ⟨q,rfl,g⟩ := k
  obtain rfl := (transcendental_iff_injective.mp hx.algebraicClosure) e
  exact fun t => (f t).symm.trans (g t)

lemma Path.arg (x : F) : Path x x (fun t => t) := ⟨X,aeval_X _,fun _ => aeval_X _⟩
lemma Path.const (x : F) (h : IsAlgebraic ℚ a) : Path x a (fun _ => a) :=
  ⟨C ⟨a,mem_algebraicClosure_iff.mpr h⟩,aeval_C _ _,fun _ => aeval_C _ _⟩

lemma Path.add (h : Path x a f) (k : Path x b g) :
    Path x (a+b) (fun t => f t + g t) := by
  obtain ⟨p,rfl,m⟩ := h
  obtain ⟨q,rfl,n⟩ := k
  exact ⟨p+q,map_add ..,fun t => by rw [map_add,m,n]⟩

lemma Path.sub (h : Path x a f) (k : Path x b g) :
    Path x (a-b) (fun t => f t - g t) := by
  obtain ⟨p,rfl,m⟩ := h
  obtain ⟨q,rfl,n⟩ := k
  exact ⟨p-q,map_sub ..,fun t => by rw [map_sub,m,n]⟩

lemma Path.mul (h : Path x a f) (k : Path x b g) :
    Path x (a*b) (fun t => f t * g t) := by
  obtain ⟨p,rfl,m⟩ := h
  obtain ⟨q,rfl,n⟩ := k
  exact ⟨p*q,map_mul ..,fun t => by rw [map_mul,m,n]⟩

lemma Path.neg (h : Path x a f) : Path x (-a) (fun t => -f t) := by
  obtain ⟨p,rfl,m⟩ := h
  exact ⟨-p,map_neg ..,fun t => by rw [map_neg,m]⟩

lemma Path.pow (n : ℕ) (h : Path x a f) : Path x (a^n) (fun t => f t ^ n) := by
  obtain ⟨p,rfl,m⟩ := h
  exact ⟨p^n,map_pow ..,fun t => by rw [map_pow,m]⟩

lemma Path.div (h : Path x a f) (k : IsAlgebraic ℚ b) :
    Path x (a/b) (fun t => f t / b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const x k.inv)

end Prism
end OAI.NumberTheory.RankCircuits.XL.EC
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Span -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

def Span (F : Type*) [Field F] := Submodule ℤ F

namespace Span

variable {F : Type*} [Field F]

instance : SetLike (Span F) F := inferInstanceAs (SetLike (Submodule ℤ F) F)

instance : CommSemiring (Span F) := inferInstanceAs (CommSemiring (Submodule ℤ F))

abbrev latt : CompleteLattice (Span F) := inferInstanceAs (CompleteLattice (Submodule ℤ F))


abbrev copyCL {α : Type*} (L : CompleteLattice α)
    (le : α → α → Prop) (sup : α → α → α) (bot : α)
    (eqs : le = L.le ∧ sup = L.sup ∧ bot = L.bot) :
    CompleteLattice α where
  le := le
  lt a b := le a b ∧ ¬le b a
  le_refl := by rw [eqs.1]; exact L.le_refl
  le_trans := by rw [eqs.1]; exact L.le_trans
  le_antisymm := by rw [eqs.1]; exact L.le_antisymm
  sup := sup
  le_sup_left := by rw [eqs.1, eqs.2.1]; exact L.le_sup_left
  le_sup_right := by rw [eqs.1, eqs.2.1]; exact L.le_sup_right
  sup_le := by rw [eqs.1, eqs.2.1]; exact L.sup_le
  inf := L.inf
  inf_le_left := by rw [eqs.1]; exact L.inf_le_left
  inf_le_right := by rw [eqs.1]; exact L.inf_le_right
  le_inf := by rw [eqs.1]; exact L.le_inf
  sSup := L.sSup
  sInf := L.sInf
  isLUB_sSup := by rw [eqs.1]; exact L.isLUB_sSup
  isGLB_sInf := by rw [eqs.1]; exact L.isGLB_sInf
  top := L.top
  le_top := by rw [eqs.1]; exact L.le_top
  bot := bot
  bot_le := by rw [eqs.1, eqs.2.2]; exact L.bot_le

lemma lattEqs :
    (fun A B : Span F => ∀ ⦃x : F⦄, x ∈ A → x ∈ B) = latt.le ∧
    (fun A B : Span F => A + B) = latt.sup ∧
    (0 : Span F) = latt.bot := ⟨rfl, rfl, rfl⟩

instance : CompleteLattice (Span F) :=
  copyCL latt _ _ _ lattEqs

instance : AddSubgroupClass (Span F) F :=
  inferInstanceAs (AddSubgroupClass (Submodule ℤ F) F)

instance : IsConcreteLE (Span F) F := ⟨Iff.rfl⟩

instance : MulLeftMono (Span F) := inferInstanceAs (MulLeftMono (Submodule ℤ F))
instance : MulRightMono (Span F) := inferInstanceAs (MulRightMono (Submodule ℤ F))
instance : CanonicallyOrderedAdd (Span F) := inferInstanceAs (CanonicallyOrderedAdd (Submodule ℤ F))
instance : IsOrderedRing (Span F) := inferInstanceAs (IsOrderedRing (Submodule ℤ F))
instance : NoZeroDivisors (Span F) := inferInstanceAs (NoZeroDivisors (Submodule ℤ F))
instance : Nontrivial (Span F) := inferInstanceAs (Nontrivial (Submodule ℤ F))
instance : Div (Span F) := inferInstanceAs (Div (Submodule ℤ F))

variable {A B C : Span F} {x y : F} {ι : Sort*}

lemma ext (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := SetLike.ext h


def ofPred (P : F → Prop) (zero : P 0) (sub : ∀ ⦃x y⦄, P x → P y → P (x - y)) :
    Span F :=
  let neg {x} (h : P x) : P (-x) := zero_sub x ▸ sub zero h
  let G : AddSubgroup F :=
    { carrier := {x | P x}
      zero_mem' := zero
      neg_mem' := neg
/- -/ add_mem' := fun {x y} h g => sub_neg_eq_add x y ▸ sub h (neg g) }
  G.toIntSubmodule

lemma mem_ofPred {P : F → Prop} {zero sub} : x ∈ ofPred P zero sub ↔ P x := Iff.rfl

@[simp]
lemma mem_zero : x ∈ (0 : Span F) ↔ x = 0 := Iff.rfl

lemma one_le : 1 ≤ A ↔ (1 : F) ∈ A := Submodule.one_le

lemma mem_add : x ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = x := Submodule.mem_sup

@[simp]
lemma mem_top (x : F) : x ∈ (⊤ : Span F) := trivial

@[simp]
lemma mem_inf : x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

@[simp]
lemma mem_iInf {s : ι → Span F} : x ∈ ⨅ i, s i ↔ ∀ i, x ∈ s i :=
  Submodule.mem_iInf _

lemma mul_le : A * B ≤ C ↔ ∀ ⦃x y : F⦄, x ∈ A → y ∈ B → x * y ∈ C :=
  Submodule.mul_le.trans ⟨fun h _ _ x y => h _ x _ y, fun h _ x _ y => h x y⟩

lemma mul_mem (xA : x ∈ A) (yB : y ∈ B) : x * y ∈ A * B :=
  mul_le.mp le_rfl xA yB

lemma mem_div : x ∈ A / B ↔ ∀ ⦃y : F⦄, y ∈ B → x * y ∈ A := Iff.rfl

lemma le_div : A ≤ B / C ↔ A * C ≤ B := by
  rw [mul_le]
  exact ⟨fun h _ _ x y => mem_div.mp (h x) y,
    fun h _ x => mem_div.mpr fun _ y => h x y⟩

end Span

variable {F : Type*} [Field F]

def hull (s : Set F) : Span F := Submodule.span ℤ s

variable {A B : Span F} {s : Set F} {x y : F}

lemma hull_le : hull s ≤ A ↔ ∀ ⦃x⦄, x ∈ s → x ∈ A := Submodule.span_le
lemma mem_hull (h : x ∈ s) : x ∈ hull s := hull_le.mp le_rfl h

def atom (x : F) : Span F := hull {x}

@[simp]
lemma atom_le : atom x ≤ A ↔ x ∈ A := by simp [atom, hull_le]

lemma mem_mul_atom : y ∈ A * atom x ↔ ∃ a ∈ A, a * x = y := by
  exact Submodule.mem_mul_span_singleton



lemma mem_atom (x : F) : x ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) := atom_le.mp le_rfl

lemma mem_atom_mul : y ∈ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * A ↔ ∃ a ∈ A, x * a = y := by
  simpa only [mul_comm] using (mem_mul_atom (x := x) (y := y) (A := A))

lemma atom_mul (x y : F) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x * y)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) := by
  exact map_mul (Submodule.spanSingleton ℤ) x y

@[simp] lemma atom_zero : atom (0 : F) = 0 := Submodule.span_zero_singleton ℤ
@[simp] lemma atom_one : atom (1 : F) = 1 := Submodule.one_eq_span.symm

lemma atom_pow (x : F) (n : ℕ) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x ^ n)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) ^ n := by
  induction n with
  | zero => simp
  | succ n h => rw [pow_succ, pow_succ, atom_mul, h]

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Defs -/
section
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]


def Over (R M : Span F) : Prop := R * M ≤ M


structure Box (R : Span F) : Prop where
  one : 1 ≤ R
  over : Over R R


structure Pocket (R M : Span F) : Prop where
  over : Over R M
  le : M ≤ R

structure UnitAt (R : Span F) (x : F) : Prop where
  ne : x ≠ 0
  mem : x ∈ R
  inv_mem : x⁻¹ ∈ R

structure PrimeAt (R P : Span F) : Prop where
  box : Box R
  pocket : Pocket R P
  proper : ¬1 ≤ P
  prime : ∀ ⦃x y : F⦄, x ∈ R → y ∈ R → x * y ∈ P → x ∈ P ∨ y ∈ P

structure Local (R m : Span F) : Prop where
  box : Box R
  pocket : Pocket R m
  proper : ¬1 ≤ m
  inv : ∀ ⦃x : F⦄, x ∈ R → x ∉ m → x⁻¹ ∈ R


structure Safe (K : Span F) : Prop where
  box : Box K
  inv : ∀ ⦃x : F⦄, x ∈ K → x⁻¹ ∈ K

structure MaxAt (R m : Span F) : Prop where
  box : Box R
  pocket : Pocket R m
  proper : ¬1 ≤ m
  maximal : ∀ ⦃I⦄, Pocket R I → m ≤ I → (¬1 ≤ I) → I ≤ m

def FG (R M : Span F) : Prop := ∃ s : Finset F, R * hull s = M

structure Noeth (R M : Span F) : Prop where
  over : Over R M
  small : ∀ ⦃N⦄, Over R N → N ≤ M → FG R N


def den (R : Span F) (s : Set F) : Span F :=
  hull {x | ∃ y ∈ s, y * x ∈ R}

def loc (R P : Span F) : Span F := den R {y | y ∈ R ∧ y ∉ P}


def frac (R : Span F) : Span F := loc R 0


def adj (R : Span F) (x : F) : Span F := R * hull (Set.range fun n : ℕ => x ^ n)


def subfield (K : Subfield F) : Span F := hull K

@[simp] lemma mem_subfield {K : Subfield F} {x : F} : x ∈ subfield K ↔ x ∈ K := by
  let S := Span.ofPred (· ∈ K) (zero_mem _) (fun _ _ => sub_mem)
  have h {y} : y ∈ S ↔ y ∈ K := Span.mem_ofPred
  exact ⟨fun H => h.mp (hull_le.mpr (fun _ => h.mpr) H), fun H => mem_hull H⟩

variable {R M : Span F} {x y : F}

lemma Over.mul_mem (h : Over R M) (hx : x ∈ R) (hy : y ∈ M) : x * y ∈ M :=
  Span.mul_le.mp h hx hy

lemma Box.one_mem (r : Box R) : (1 : F) ∈ R := Span.one_le.mp r.one
lemma Box.mul_mem (r : Box R) : x ∈ R → y ∈ R → x * y ∈ R := r.over.mul_mem
lemma Box.pow_mem (r : Box R) (hx : x ∈ R) (n : ℕ) : x ^ n ∈ R := by
  induction n with
  | zero => simpa using r.one_mem
  | succ n ih => rw [pow_succ]; exact r.mul_mem ih hx

lemma safe_subfield (K : Subfield F) : Safe (subfield K) where
  box := ⟨Span.one_le.mpr (mem_subfield.mpr K.one_mem), Span.mul_le.mpr fun _ _ hx hy =>
    mem_subfield.mpr (K.mul_mem (mem_subfield.mp hx) (mem_subfield.mp hy))⟩
  inv _ hx := mem_subfield.mpr (K.inv_mem (mem_subfield.mp hx))

lemma Local.prime (h : Local R M) : PrimeAt R M where
  box := h.box
  pocket := h.pocket
  proper := h.proper
  prime x y hx _ hp := by
    refine or_iff_not_imp_left.mpr fun nh => ?_
    have nx : x ≠ 0 := fun e => nh (e ▸ zero_mem M)
    simpa only [inv_mul_cancel_left₀ nx] using h.pocket.over.mul_mem (h.inv hx nh) hp

end OAI.NumberTheory.RankCircuits.XL.Silk
end
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Rules -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F]
variable (A B C D E T : Span F)


def M (A B C : Span F) : Prop := A * B ≤ C

lemma m_zero : M 0 A B := by
  unfold M
  rw [zero_mul]
  exact bot_le

lemma m_refl : M A 1 A := by
  unfold M
  rw [mul_one]

lemma m_swap : M A B C → M B A C := by
  unfold M
  rw [mul_comm]
  exact id

lemma m_pre (D : Span F) (h : M A 1 D) (g : M D B C) : M A B C := by
  unfold M at *
  rw [mul_one] at h
  exact (mul_le_mul_left h B).trans g

lemma m_post (D : Span F) (h : M A B D) (g : M D 1 C) : M A B C := by
  unfold M at *
  rw [mul_one] at g
  exact h.trans g

lemma m_join (e : A ≤ D + E) (h : M D B C) (g : M E B C) : M A B C := by
  unfold M at *
  apply (mul_le_mul_left e B).trans
  rw [add_mul]
  exact sup_le h g

lemma m_meet (e : D ⊓ E ≤ C) (h : M A B D) (g : M A B E) : M A B C :=
  le_trans (le_inf h g) e

lemma m_prod (e : A ≤ D * E) (h : M D B T) (g : M E T C) : M A B C := by
  unfold M at *
  apply (mul_le_mul_left e B).trans
  rw [mul_comm D, mul_assoc]
  exact le_trans (mul_le_mul_right h E) g

lemma m_prod' (e : A ≤ E * D) (h : M D B T) (g : M E T C) : M A B C :=
  m_prod A B C D E T ((mul_comm E D) ▸ e) h g

lemma m_diag (e : ∀ X, M D X X → M A X X) (h : M D B B) : M A B B :=
  e B h

lemma m_div (e : E / D ≤ C) (h : M A T E) (g : M D B T) : M A B C := by
  unfold M at *
  refine le_trans (Span.le_div.mpr ?_) e
  rw [mul_assoc, mul_comm B D]
  exact le_trans (mul_le_mul_right g A) h

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Objects -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

abbrev s_zero (F : Type*) [Field F] := (0 : Span F)
abbrev s_one (F : Type*) [Field F] := (1 : Span F)

variable (A B C : Span F)
abbrev s_add := A + B
abbrev s_mul := A * B
abbrev s_inf := A ⊓ B
abbrev s_div := A / B
abbrev s_top (F : Type*) [Field F] := (⊤ : Span F)
abbrev s_le := A ≤ B
abbrev s_mem (x : F) (A : Span F) := x ∈ A

lemma forward (h : M A 1 B) : A ≤ B := by unfold M at h; rwa [mul_one] at h
lemma backward (h : A ≤ B) : M A 1 B := by unfold M; rwa [mul_one]

lemma memForward (x : F) (A : Span F) (h : M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) 1 A) : x ∈ A :=
  atom_le.mp (forward _ _ h)

lemma memBackward (x : F) (A : Span F) (h : x ∈ A) : M (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) 1 A :=
  backward _ _ (atom_le.mpr h)

lemma eqL : A = B → A ≤ B := le_of_eq
lemma eqR : A = B → B ≤ A := ge_of_eq

lemma ident : A ≤ A := le_rfl
lemma addLeft : A ≤ A + B := le_sup_left
lemma addRight : B ≤ A + B := le_sup_right
lemma infLeft : A ⊓ B ≤ A := inf_le_left
lemma infRight : A ⊓ B ≤ B := inf_le_right
lemma divMul : M (A / B) B A := Span.le_div.mp le_rfl
lemma bound : A ≤ ⊤ := le_top
end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Powers -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

abbrev s_pow (A : Span F) (n : ℕ) := A ^ n
abbrev ghost (A : Span F) (n : ℕ) := A ^ n.pred
abbrev positive (n : ℕ) := 0 < n

variable (A B : Span F) (n : ℕ)

lemma positiveLit (n : ℕ) : positive (n+1) := Nat.zero_lt_succ _

lemma powerDiag : ∀ B, M A B B → M (A^n) B B := by
  intro X h
  unfold M at *
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_right h _) ih

lemma ghostDiag : ∀ B, M A B B → M (ghost A n) B B :=
  powerDiag A n.pred

lemma powZeroBack (h : A^n ≤ 0) : A ≤ 0 :=
  le_of_eq (eq_zero_of_pow_eq_zero (le_antisymm h bot_le))

lemma powOne (h : 1 ≤ A) : 1 ≤ A ^ n := one_le_pow₀ h

lemma powMono (h : A ≤ B) : A^n ≤ B^n := pow_le_pow_left₀ bot_le h n

lemma powAdd (n m : ℕ) : A^(n+m) = A^n*A^m := pow_add A n m

lemma powZeroEx : A^(0:ℕ) = 1 := pow_zero A

lemma powOneEx : A^(1:ℕ) = A := pow_one A

lemma splitLE (h : positive n) : A ^ n ≤ ghost A n * A :=
  (by rw [ghost, ← pow_succ, show n.pred + 1 = n from Nat.succ_pred_eq_of_pos h])

lemma splitGE (h : positive n) : ghost A n * A ≤ A ^ n :=
  (by rw [ghost, ← pow_succ, show n.pred + 1 = n from Nat.succ_pred_eq_of_pos h])

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Pins -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

noncomputable section
variable {F : Type*} [Field F]

abbrev cz (F : Type*) [Field F] : F := 0
abbrev co (F : Type*) [Field F] : F := 1
abbrev cn (F : Type*) [Field F] (n : ℕ) : F := n
abbrev ci (F : Type*) [Field F] (n : ℤ) : F := n
abbrev plus (x y : F) := x + y
abbrev minus (x y : F) := x - y
abbrev opp (x : F) := -x
abbrev times (x y : F) := x * y
abbrev inv (x : F) := x⁻¹
abbrev slash (x y : F) := x / y
abbrev pow (x : F) (n : ℕ) := x ^ n
abbrev van (x : F) := x = 0

lemma atomNat (F : Type*) [Field F] (n : ℕ) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((n:F))) ≤ 1 := by
  rw [atom_le]
  rw [← nsmul_one]
  exact nsmul_mem (Span.one_le.mp le_rfl) n

lemma atomInt (F : Type*) [Field F] (n : ℤ) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((n:F))) ≤ 1 := by
  rw [atom_le]
  rw [← zsmul_one]
  exact zsmul_mem (Span.one_le.mp le_rfl) n

variable (x y z : F)
lemma negEq : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (-x)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) :=
  le_antisymm (atom_le.mpr (neg_mem (mem_atom _)))
    (atom_le.mpr (by simpa using neg_mem (mem_atom (-x))))

lemma van_iff : x ∈ (0 : Span F) ↔ van x := Span.mem_zero

lemma triangleZ (e : x + y = z) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) :=
  atom_le.mpr (Span.mem_add.mpr ⟨x,mem_atom _,y,mem_atom _,e⟩)

lemma triangleX (e : x + y = z) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) := by
  subst z
  exact negEq y ▸ triangleZ _ (-y) _ (by simp)

lemma triangleY (e : x + y = z) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y)) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (z)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) :=
  triangleX _ _ _ ((add_comm y x).trans e)

lemma plus_eq : x + y = plus x y := rfl
lemma minus_eq : minus x y + y = x := sub_add_cancel x y

lemma slash_atom : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x / y)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y⁻¹)) := by rw [div_eq_mul_inv, atom_mul]

lemma inv_le : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x⁻¹)) ≤ 1 := by
  by_cases h : x = 0
  · subst x; simp only [atom_zero, zero_mul]; exact bot_le
  rw [← atom_mul, mul_inv_cancel₀ h, atom_one]

lemma inv_ge (h : ¬ van x) : 1 ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x)) * (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x⁻¹)) := by
  rw [← atom_mul, mul_inv_cancel₀ h, atom_one]

lemma invVan (h : van x) : van x⁻¹ := by
  unfold van at *
  rw [h, inv_zero]

end

lemma nonzero (F : Type*) [Field F] : ¬(1 : Span F) ≤ 0 :=
  fun h => one_ne_zero (le_antisymm h bot_le)

lemma noDiv {F : Type*} [Field F] (A B : Span F) (h : M A B 0)
    (na : ¬ A ≤ 0) : B ≤ 0 :=
  (mul_eq_zero.mp (le_antisymm h bot_le) |>.resolve_left fun e => na e.le).le
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Packages -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F] (R P A B : Span F)

lemma prime_mul (h : PrimeAt R P) (ha : A ≤ R) (hb : B ≤ R) (e : M A B P)
    (hna : ¬ A ≤ P) : B ≤ P := by
  intro y hy
  by_contra n
  exact hna fun x hx =>
    (h.prime (ha hx) (hb hy) (Span.mul_le.mp e hx hy)).resolve_right n

lemma prime_pow (n : ℕ) (h : PrimeAt R P) (ha : A ≤ R) (e : A ^ n ≤ P) : A ≤ P := by
  intro x hx
  have hx' : x ^ n ∈ P := e (atom_le.mp (by
    rw [atom_pow]
    exact pow_le_pow_left₀ bot_le (atom_le.mpr hx) n))
  clear e
  induction n with
  | zero =>
    rw [pow_zero] at hx'
    exact (h.proper (Span.one_le.mpr hx')).elim
  | succ n ih =>
    rw [pow_succ] at hx'
    exact (h.prime (h.box.pow_mem (ha hx) n) (ha hx) hx').elim ih id

lemma local_inv (x : F) (h : Local R P) (hx : x ∈ R) (n : x ∉ P) : x⁻¹ ∈ R :=
  h.inv hx n

lemma safe_inv (x : F) (h : Safe R) (hx : x ∈ R) : x⁻¹ ∈ R := h.inv hx

lemma local_inv' (x : F) (h : Local R P) (hx : x⁻¹ ∈ R) (n : x⁻¹ ∉ P) : x ∈ R := by
  simpa only [inv_inv] using h.inv hx n

lemma safe_inv' (x : F) (h : Safe R) (hx : x⁻¹ ∈ R) : x ∈ R := by
  simpa only [inv_inv] using h.inv hx

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Gates -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable (p q : Prop)
lemma mp (h : p → q) : p → q := h
lemma imp1 (h : ¬p) : p → q := fun a => (h a).elim
lemma imp2 (h : q) : p → q := fun _ => h
lemma select (h : p ∨ q) (n : ¬q) : p := h.resolve_right n
lemma ff (h : False) : False := h

variable {F : Type*} [Field F]
lemma eqSpan (A B : Span F) : A ≤ B → B ≤ A → A = B := le_antisymm
lemma eqEl (x y : F) : van (x-y) ↔ x = y := sub_eq_zero

lemma subfieldLe (k l : Subfield F) : subfield k ≤ subfield l ↔ k ≤ l :=
  ⟨fun h _ a => mem_subfield.mp (h (mem_subfield.mpr a)),
   fun h _ a => mem_subfield.mpr (h (mem_subfield.mp a))⟩

lemma zeroNat (n : ℕ) : ¬positive n ↔ n = 0 := by simp [positive]
end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Chords -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F]
variable (a b c d : F)

lemma diffAdd : (a-c) + (b-d) = (a+b) - (c+d) :=
  (add_sub_add_comm a b c d).symm

lemma diffSub : ((a-b)-(c-d)) + (b-d) = a-c := by
  rw [sub_sub_sub_comm, sub_add_cancel]

lemma diffMul : a * (b-d) + (a-c) * d = a*b - c*d := by
  rw [mul_sub, sub_mul, ← add_sub_assoc, sub_add_cancel]

lemma diffPow (n : ℕ) :
    (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a^n - b^n)) ≤ (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a-b)) * ((OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) + (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)))^n.pred := by
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self,atom_zero]; exact bot_le
  | succ n ih =>
    by_cases hn : n = 0
    · subst n; simp
    rw [pow_succ,pow_succ,Nat.pred_succ]
    refine le_trans (triangleZ _ _ _ (diffMul ..)) (sup_le ?_ ?_)
    · rw [atom_mul, atom_pow, mul_comm]
      exact mul_le_mul_right (pow_le_pow_left₀ bot_le le_sup_left n) _
    · rw [atom_mul]
      apply le_trans (mul_le_mul_left ih _)
      rw [mul_assoc]
      apply mul_le_mul_right
      conv_rhs => arg 2; rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)]
      rw [pow_succ]
      exact mul_le_mul_right le_sup_right _

lemma chord0 : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a-b)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a-b)) := rfl
lemma chord1 : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a-(a-b))) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) := by rw [sub_sub_cancel]
lemma chord2 : (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((a+b)-b)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (a)) := by rw [add_sub_cancel_right]
lemma chord3 : (OAI.NumberTheory.RankCircuits.XL.Silk.atom ((a+b)-a)) = (OAI.NumberTheory.RankCircuits.XL.Silk.atom (b)) := by rw [add_sub_cancel_left]

variable (x y z : F) (A B C : Span F)

lemma chordFlip (h : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x-y)) = A) : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y-x)) = A := by
  rw [← neg_sub, negEq, h]

lemma chordLoop (h : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x-x)) = A) : A ≤ 0 := by
  rw [← h, sub_self, atom_zero]

lemma chordSame (h : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x-y)) = A) (g : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x-y)) = B) : A = B := h.symm.trans g

lemma chordThird (h : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x-y)) = A) (g : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (y-z)) = B) (k : (OAI.NumberTheory.RankCircuits.XL.Silk.atom (x-z)) = C) :
    C ≤ A + B := by
  rw [← h, ← g, ← k]
  exact triangleZ _ _ _ (sub_add_sub_cancel ..)

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Formula -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

abbrev Subs (F : Type*) [Field F] := Subfield F
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

/- @MOD OAI.NumberTheory.RankCircuits.XL.Silk.Tactic -/
section
section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F] (A B C D E : Span F)

lemma flipProd (h : A ≤ B*C) : A ≤ C*B := by rw [mul_comm]; exact h

lemma rotateProd (h : A ≤ B*C) (g : B ≤ D*E) : A ≤ D * (E*C) := by
  rw [← mul_assoc]
  exact le_trans h (mul_le_mul_left g _)

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
end
end

