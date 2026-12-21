import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
Inner mappings and the central series of a loop.
The conventions for T, L, R, a, K follow Robert Veroff's AIM Project,
https://www.cs.unm.edu/~veroff/AIM_REDONE/ .
-/
noncomputable section
namespace AimBound

def IsLoop (A : Type) [Mul A] [One A] : Prop :=
  (∀ x : A, 1*x=x) ∧ (∀ x : A, x*1=x) ∧
    (∀ a : A, Function.Bijective (a * ·)) ∧ (∀ a : A, Function.Bijective (· * a))

class Laws (A : Type) [Mul A] [One A] : Prop where
  laws : IsLoop A

variable {A : Type} [Mul A] [One A]

def Central (z : A) : Prop :=
  (∀ x : A, z*x=x*z) ∧
    ∀ x y : A, z*(x*y)=(z*x)*y ∧ x*(z*y)=(x*z)*y ∧ x*(y*z)=(x*y)*z

def Series : ℕ → ∀ (A : Type) [Mul A] [One A], Prop :=
  Nat.rec (motive := fun _ => ∀ (A : Type) [Mul A] [One A], Prop)
    (fun A _ _ => IsLoop A ∧ Subsingleton A)
    (fun _ F A _ _ => IsLoop A ∧ ∃ (D : Type) (_ : Mul D) (_ : One D) (f : A →ₙ* D),
      Function.Surjective f ∧ (∀ z : A, f z = 1 → Central z) ∧ F D)

variable [Laws A]

theorem oneM (x : A) : 1 * x = x := (Laws.laws (A := A)).1 x
theorem mulO (x : A) : x * 1 = x := (Laws.laws (A := A)).2.1 x
theorem canL {x y z : A} (e : x * y = x * z) : y = z :=
  ((Laws.laws (A := A)).2.2.1 x).1 e
theorem canR {x y z : A} (e : y * x = z * x) : y = z :=
  ((Laws.laws (A := A)).2.2.2 x).1 e

def l (x : A) : Equiv.Perm A :=
  Equiv.ofBijective (x * ·) ((Laws.laws (A := A)).2.2.1 x)
def r (x : A) : Equiv.Perm A :=
  Equiv.ofBijective (· * x) ((Laws.laws (A := A)).2.2.2 x)
def b (x y : A) := (l x).symm y
def s (x y : A) := (r y).symm x
theorem bMul (x y : A) : b x (x * y) = y := (l x).symm_apply_apply y
theorem mulB (x y : A) : x * b x y = y := (l x).apply_symm_apply y
theorem sMul (x y : A) : s (x * y) y = x := (r y).symm_apply_apply x
theorem mulS (x y : A) : s x y * y = x := (r y).apply_symm_apply x
theorem bSelf (x : A) : b x x = 1 := by
  apply canL (x := x)
  rw [mulB, mulO]

def K (x y : A) := b (y*x) (x*y)
def a (x y z : A) := b (x*(y*z)) ((x*y)*z)
def T (u x : A) := b x (u*x)
def L (u x y : A) := b (y*x) (y*(x*u))
def R (u x y : A) := s ((u*x)*y) (x*y)

def Mlt (A : Type) [Mul A] [One A] [Laws A] : Subgroup (Equiv.Perm A) :=
  Subgroup.closure (Set.range l ∪ Set.range r)
def Inn (A : Type) [Mul A] [One A] [Laws A] : Subgroup (Equiv.Perm A) :=
  Mlt A ⊓ MulAction.stabilizer (Equiv.Perm A) (1 : A)

def AbelianInn (A : Type) [Mul A] [One A] [Laws A] : Prop :=
  ∀ u v : Inn A, u*v=v*u
theorem lmem (x : A) : l x ∈ Mlt A := Subgroup.subset_closure (Or.inl ⟨x,rfl⟩)
theorem rmem (x : A) : r x ∈ Mlt A := Subgroup.subset_closure (Or.inr ⟨x,rfl⟩)

def iT (x : A) : Inn A :=
  ⟨(l x)⁻¹ * r x, (Mlt A).mul_mem ((Mlt A).inv_mem (lmem x)) (rmem x), by
    change T 1 x = 1
    rw [T, oneM, bSelf]⟩
def iL (x y : A) : Inn A :=
  ⟨(l (y*x))⁻¹ * (l y * l x), (Mlt A).mul_mem ((Mlt A).inv_mem (lmem _))
      ((Mlt A).mul_mem (lmem _) (lmem _)), by
    change L 1 x y = 1
    rw [L, mulO, bSelf]⟩
def iR (x y : A) : Inn A :=
  ⟨(r (x*y))⁻¹ * (r y * r x), (Mlt A).mul_mem ((Mlt A).inv_mem (rmem _))
      ((Mlt A).mul_mem (rmem _) (rmem _)), by
    change R 1 x y = 1
    rw [R, oneM]
    exact canR ((mulS _ _).trans (oneM _).symm)⟩

class Identities (A : Type) [Mul A] [One A] [Laws A] : Prop where
  TT (u x y : A) : T (T u x) y = T (T u y) x
  TL (u x y z : A) : T (L u x y) z = L (T u z) x y
  TR (u x y z : A) : T (R u x y) z = R (T u z) x y
  LR (u x y z w : A) : L (R u x y) z w = R (L u z w) x y
  LL (u x y z w : A) : L (L u x y) z w = L (L u z w) x y
  RR (u x y z w : A) : R (R u x y) z w = R (R u z w) x y

theorem identitiesOfAbelian (h : AbelianInn A) : Identities A := by
  have h' (i j : Inn A) (x : A) : i.val (j.val x) = j.val (i.val x) :=
    congrArg (fun e : Inn A => e.val x) (h i j)
  exact ⟨fun u x y => h' (iT y) (iT x) u,
    fun u x y z => h' (iT z) (iL x y) u, fun u x y z => h' (iT z) (iR x y) u,
    fun u x y z w => h' (iL z w) (iR x y) u,
    fun u x y z w => h' (iL z w) (iL x y) u,
    fun u x y z w => h' (iR z w) (iR x y) u⟩

end AimBound
