import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC04b
import Conjectures.Bsd.ClosureExportTowerBridge

/-!
BSD desk C05/C06 nearest-vocabulary export, built on the verified C04b, C03ext/C03ext3, C03V2,
C02, C07C08 and TowerBridge modules.
Carrier: atom_sq from C05/Perm/ChargeMoment.lean, inlined as a Mathlib-only sign-square identity.
Exports under Conjectures.Bsd.SeedC05: permutation sign charge vocabulary (PermCharge), atom and
its square/additivity laws, and the stack diagonal sign and indicator maps.
HasPerm, RFTransport/RTheory and C06 Stage stay blocked by the Flag/Tower stacks; see REPORT.
-/

noncomputable section

open scoped BigOperators

namespace Conjectures.Bsd

/-- Carrier: the permutation sign atom of a sign pair has square one. -/
theorem ClosureExportRadcomC05Ext :
    ∀ {I : Type*} {n : ℕ} (π : Equiv.Perm I) (x : Fin n × I) (z : (I → ZMod 2) × (I → ZMod 2)), ((if z.1 x.2 = 0 then (1 : ℝ) else -1) * (if z.2 (π x.2) = 0 then (1 : ℝ) else -1)) ^ 2 = 1 := by
  intro I n π x z
  have h1 : (if z.1 x.2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
    by_cases h : z.1 x.2 = 0 <;> simp [h]
  have h2 : (if z.2 (π x.2) = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
    by_cases h : z.2 (π x.2) = 0 <;> simp [h]
  rw [mul_pow, h1, h2, one_mul]

end Conjectures.Bsd

namespace Conjectures.Bsd.SeedC05

namespace PermCharge

/-- ±1 according to bit. -/
def signVal (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

/-- Independent left and right bits. -/
abbrev Signs (I : Type*) := (I → ZMod 2) × (I → ZMod 2)

theorem eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

@[simp] theorem signVal_zero : signVal 0 = 1 := by simp [signVal]
@[simp] theorem signVal_one : signVal 1 = -1 := by simp [signVal]

@[simp] theorem signVal_sq (x : ZMod 2) : signVal x ^ 2 = 1 := by
  rcases eq_zero_or_one x with rfl | rfl <;> simp

@[simp] theorem signVal_mul_self (x : ZMod 2) : signVal x * signVal x = 1 := by
  rw [← sq, signVal_sq]

@[simp] theorem abs_signVal (x : ZMod 2) : |signVal x| = 1 := by
  rcases eq_zero_or_one x with rfl | rfl <;> simp

theorem signVal_add (x y : ZMod 2) : signVal (x + y) = signVal x * signVal y := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_one x with rfl | rfl <;>
    rcases eq_zero_or_one y with rfl | rfl <;> simp [h]

/-- Bit vector as real signs. -/
def signVec {ι : Type*} (q : ι → ZMod 2) : ι → ℝ := fun i => signVal (q i)

theorem signVec_apply {ι : Type*} (q : ι → ZMod 2) (i : ι) : signVec q i = signVal (q i) := rfl

@[simp] theorem signVec_sq {ι : Type*} (q : ι → ZMod 2) (i : ι) : signVec q i ^ 2 = 1 :=
  signVal_sq _

@[simp] theorem signVec_mul_self {ι : Type*} (q : ι → ZMod 2) (i : ι) :
    signVec q i * signVec q i = 1 := signVal_mul_self _

/-- Bit tested in the displacement estimate. -/
def parity {I : Type*} [Fintype I] (π : Equiv.Perm I) (z : Signs I) : ZMod 2 :=
  ∑ i, z.1 i * z.2 (π i)

/-- Slope of the permutation summand. -/
def slope {I : Type*} [Fintype I] (π : Equiv.Perm I) (x y : I → ℝ) : ℝ :=
  (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card I)

/-- Test at one sign pair. -/
def single {I : Type*} [Fintype I] (π : Equiv.Perm I) (z : Signs I) : ℝ :=
  slope π (fun i => signVal (z.1 i)) (fun i => signVal (z.2 i))

/-- Pooled test at n sign pairs. -/
def pooled {I : Type*} [Fintype I] (π : Equiv.Perm I) {n : ℕ} (z : Fin n → Signs I) : ℝ :=
  ∑ t, single π (z t)

/-- Sign atom at one position and sign pair. -/
def atom {I : Type*} {n : ℕ} (π : Equiv.Perm I) (x : Fin n × I) (z : Fin n → Signs I) : ℝ :=
  signVal ((z x.1).1 x.2) * signVal ((z x.1).2 (π x.2))

theorem atom_add {I : Type*} {n : ℕ} (π : Equiv.Perm I) (x : Fin n × I)
    (z z' : Fin n → Signs I) :
    atom π x (z + z') = atom π x z * atom π x z' := by
  simp only [atom, Pi.add_apply, Prod.fst_add, Prod.snd_add, signVal_add]
  ring

theorem atom_sq {I : Type*} {n : ℕ} (π : Equiv.Perm I) (x : Fin n × I)
    (z : Fin n → Signs I) : atom π x z ^ 2 = 1 := by
  simp [atom, mul_pow]

end PermCharge

end Conjectures.Bsd.SeedC05

namespace Conjectures.Bsd.SeedC03.Sheet.Stack

open Conjectures.Bsd.SeedC03
open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

/-- Diagonal sign given by bits: one negates the summand. -/
def diagSign (a : ι → ZMod 2) : C.Arr :=
  s.diag s fun i => if a i = 0 then (s.part i).id else -(s.part i).id

/-- Diagonal projector onto a subset of summands. -/
def diagInd (U : Set ι) : C.Arr :=
  s.diag s fun i => if i ∈ U then (s.part i).id else (s.part i).zero (s.part i)

end Conjectures.Bsd.SeedC03.Sheet.Stack
