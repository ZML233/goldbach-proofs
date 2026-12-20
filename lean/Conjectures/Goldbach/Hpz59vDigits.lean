import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

theorem Conjectures.Goldbach.Hpz59vDigits : (by
  classical
  exact
    ∀ (X : Finset ℕ) (m : ℕ) (k : ℕ → ℕ) (u : ℕ → ℕ → ℕ),
      0 < m → (∀ x ∈ X, ∀ y ∈ X, x % m = y % m → x = y) →
      (∀ x ∈ X, k x ≤ 4) → (∀ x ∈ X, ∀ j : ℕ, j + 1 < k x → Odd (u x j)) →
      let P := fun x j => x + m * (∑ i ∈ Finset.range j, (u x i)^2)
      let Y := X.biUnion (fun x => (Finset.range (k x)).image (P x))
      Y.card = (∑ x ∈ X, k x) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, a % (4*m) = b % (4*m) → a = b) := by
  intro X m k u hm hx hk hu P Y
  have sums : ∀ x ∈ X, ∀ j < k x, (∑ i ∈ range j, (u x i)^2) ≡ j [MOD 4] := by
    intro x xx j
    induction j with
    | zero => intro _; simp [Nat.ModEq]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : (u x j)^2 ≡ 1 [MOD 4] := by
        obtain ⟨a,ha⟩ := hu x xx j hj
        rw [ha, show (2*a+1)^2 = 1+4*(a*a+a) by ring]
        simp [Nat.ModEq]
      rw [sum_range_succ]
      exact h1.add h2
  have inj : ∀ x ∈ X, ∀ y ∈ X, ∀ i < k x, ∀ j < k y,
      P x i ≡ P y j [MOD 4*m] → x=y ∧ i=j := by
    intro x xx y yy i hi j hj he
    have h0 := he.of_dvd (Nat.dvd_mul_left m 4)
    have eq : x = y := hx x xx y yy (by simpa [P,Nat.ModEq] using h0)
    subst y
    refine ⟨rfl,?_⟩
    dsimp [P] at he
    rw [mul_comm 4 m] at he
    have e := Nat.ModEq.mul_left_cancel' hm.ne' (Nat.ModEq.add_left_cancel' x he)
    have h := ((sums x xx i hi).symm.trans e).trans (sums x xx j hj)
    exact h.eq_of_lt_of_lt (hi.trans_le (hk x xx)) (hj.trans_le (hk x xx))
  constructor
  · dsimp only [Y]
    rw [card_biUnion]
    · apply sum_congr rfl
      intro x xx
      rw [card_image_of_injOn,card_range]
      intro i hi j hj he
      exact (inj x xx x xx i (mem_range.mp hi) j (mem_range.mp hj)
        (by rw [he])).2
    · intro x xx y yy hne
      apply disjoint_left.mpr
      intro z hz hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      obtain ⟨j,hj,he⟩ := mem_image.mp hw
      exact hne (inj x xx y yy i (mem_range.mp hi) j (mem_range.mp hj)
        (by rw [he])).1
  · intro a ha b hb he
    obtain ⟨x,xx,hax⟩ := mem_biUnion.mp ha
    obtain ⟨y,yy,hby⟩ := mem_biUnion.mp hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hax
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hby
    obtain ⟨rfl,rfl⟩ := inj x xx y yy i (mem_range.mp hi) j (mem_range.mp hj) he
    rfl
