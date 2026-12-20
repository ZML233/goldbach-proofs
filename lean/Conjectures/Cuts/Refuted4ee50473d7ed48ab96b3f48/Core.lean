import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Drift

def Frozen : Prop := by
  classical
  exact
    ∀ n : ℕ, 16384 ≤ n → Even n →
      let k := Nat.log 2 n
      let I := (Finset.Icc 3 (n-3)).filter Odd
      let good := fun x : ℕ => Nat.Prime x ∧ Nat.Prime (n-x)
      let jump := fun x i : ℕ =>
        let z := if i < 4 then x else n-x
        let d := Nat.minFac z
        let h := if i % 2 = 0 then d-1 else d+1
        let y := if i % 4 < 2 then x-h else x+h
        if Nat.Prime z ∨ y ∉ I then x else y
      ∃ h : ℕ → ℕ, (∀ x ∈ I, h x ≤ k^3) ∧
        ∀ x ∈ I, ¬ good x →
          8 + (∑ i ∈ Finset.range 8, h (jump x i)) ≤ 8*h x

def Valid (n x : ℕ) : Prop := 3 ≤ x ∧ x ≤ n-3 ∧ x % 2 = 1

instance (n x : ℕ) : Decidable (Valid n x) := by unfold Valid; infer_instance

def Good (n x : ℕ) : Prop := x.Prime ∧ (n-x).Prime

instance (n x : ℕ) : Decidable (Good n x) := by unfold Good; infer_instance

def jump (n x i : ℕ) : ℕ :=
  let z := if i < 4 then x else n-x
  let h := if i % 2 = 0 then z.minFac-1 else z.minFac+1
  let y := if i % 4 < 2 then x-h else x+h
  if z.Prime ∨ ¬ Valid n y then x else y

def Potential (n B : ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ x, Valid n x → h x ≤ B) ∧
    ∀ x, Valid n x → ¬ Good n x →
      8 + (∑ i ∈ Finset.range 8, h (jump n x i)) ≤ 8*h x

def Stable (n : ℕ) (A : Finset ℕ) (y : ℕ) : Prop :=
  ∀ h B, Potential n B h → ∃ a ∈ A, h a ≤ h y

theorem stable_of_mem {n y : ℕ} {A : Finset ℕ} (hy : y ∈ A) : Stable n A y :=
  fun _ _ _ => ⟨y, hy, le_rfl⟩

variable {n x : ℕ}

theorem Stable.bind {A T : Finset ℕ} (hs : Stable n A x)
    (hf : ∀ y ∈ A, Stable n T y) : Stable n T x := by
  intro h B hh
  obtain ⟨y, hy, hxy⟩ := hs h B hh
  obtain ⟨z, hz, hyz⟩ := hf y hy h B hh
  exact ⟨z, hz, hyz.trans hxy⟩

theorem Stable.mono {A T : Finset ℕ} (hs : Stable n A x) (h : A ⊆ T) : Stable n T x :=
  hs.bind fun _ hy => stable_of_mem (h hy)

theorem Stable.lower {A : Finset ℕ} {h : ℕ → ℕ} {B m : ℕ}
    (hs : Stable n A x) (hh : Potential n B h)
    (hm : ∀ y ∈ A, m ≤ h y) : m ≤ h x := by
  obtain ⟨a, ha, hle⟩ := hs h B hh
  exact (hm a ha).trans hle

theorem mem_iff_valid :
    x ∈ (Finset.Icc 3 (n-3)).filter Odd ↔ Valid n x := by
  simp [Valid, Finset.mem_filter, Finset.mem_Icc, Nat.odd_iff, and_assoc]

theorem jump_valid (hx : Valid n x) (i : ℕ) : Valid n (jump n x i) := by
  have aux (y z : ℕ) : Valid n (if z.Prime ∨ ¬ Valid n y then x else y) := by
    split
    · exact hx
    · rename_i h
      exact of_not_not (fun hn => h (Or.inr hn))
  unfold jump
  exact aux _ _

theorem frozen_iff :
    Frozen ↔ ∀ n : ℕ, 16384 ≤ n → Even n → ∃ h, Potential n ((Nat.log 2 n)^3) h := by
  simp only [Frozen, mem_iff_valid, Potential, Good, jump]

end Drift
