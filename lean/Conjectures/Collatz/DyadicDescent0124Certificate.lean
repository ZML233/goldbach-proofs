import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0

Finite descent data: VadimSokolov/collatz, `lean/CollatzProved.lean`.
The symbolic lifting argument is adapted from the verified
`Conjectures.Collatz.DyadicDescent0059Certificate` by carl-joseph-lee,
merged in `b25631d0c9835eeba8a73f5b7741ec65c14143bf`.
-/

namespace CollatzDyadic0124Aux

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

def orbit (k x : ℕ) : ℕ := Nat.rec x (fun _ y => step y) k

def weight (k x : ℕ) : ℕ := Nat.rec 1 (fun i w => if orbit i x % 2 = 0 then w else 3*w) k

lemma shift_step (x y : ℕ) :
    step (x + 2*y) = step x + (if x % 2 = 0 then y else 3*y) := by
  unfold step
  split_ifs <;> omega

lemma lift_orbit (k m x q : ℕ) (hk : k ≤ m) :
    orbit k (x + 2^m*q) = orbit k x + weight k x * 2^(m-k) * q := by
  induction k with
  | zero => simp [orbit,weight]
  | succ i ih =>
    change step (orbit i (x + 2^m*q)) =
      step (orbit i x) + (if orbit i x % 2 = 0 then weight i x else 3*weight i x) * 2^(m-(i+1)) * q
    rw [ih (by omega),show m-i=m-(i+1)+1 by omega,pow_succ,
      show weight i x * (2^(m-(i+1))*2)*q = 2*(weight i x*2^(m-(i+1))*q) by ring,shift_step]
    split <;> ring

lemma first_drop (m x a b : ℕ) (ha : orbit m x = a) (hb : weight m x = b)
    (hlt : a < x) (hle : b ≤ 2^m)
    (he : ∀ i < m, x ≤ orbit i x ∧ 2^m ≤ weight i x * 2^(m-i))
    (q : ℕ) :
    let n := x + 2^m*q
    orbit m n = a + b*q ∧ orbit m n < n ∧ ∀ i < m, n ≤ orbit i n := by
  dsimp only
  rw [lift_orbit m m x q le_rfl, ha,hb,Nat.sub_self,pow_zero,mul_one]
  refine ⟨rfl,Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right _ hle),?_⟩
  intro i hi
  rw [lift_orbit i m x q hi.le]
  exact Nat.add_le_add (he i hi).1 (Nat.mul_le_mul_right _ (he i hi).2)

lemma endpoint : orbit 13 6747 = 5405 := by decide +kernel
lemma endpoint_weight : weight 13 6747 = 6561 := by decide +kernel

lemma early (i : ℕ) (hi : i < 13) :
    6747 ≤ orbit i 6747 ∧ 2^13 ≤ weight i 6747 * 2^(13-i) := by
  interval_cases i <;> decide +kernel

end CollatzDyadic0124Aux

theorem Conjectures.Collatz.DyadicDescent0124Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 6747+8192*q; F 13 n = 5405+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  intro T F q
  have hPow : (2:ℕ)^13 = 8192 := by decide
  have h := CollatzDyadic0124Aux.first_drop 13 6747 5405 6561
    CollatzDyadic0124Aux.endpoint CollatzDyadic0124Aux.endpoint_weight
    (by decide) (by decide) CollatzDyadic0124Aux.early q
  dsimp only [T, F]
  simpa only [hPow, CollatzDyadic0124Aux.orbit, CollatzDyadic0124Aux.step] using h
