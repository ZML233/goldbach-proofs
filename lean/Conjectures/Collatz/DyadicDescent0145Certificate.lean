import Mathlib

/-! Finite descent data: VadimSokolov/collatz.
The symbolic lifting argument is adapted from the verified
Conjectures.Collatz.DyadicDescent0059Certificate. -/

namespace CollatzDyadic0145Aux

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

lemma endpoint : orbit 15 1095 = 659 := by decide +kernel
lemma endpoint_weight : weight 15 1095 = 19683 := by decide +kernel

lemma early (i : ℕ) (hi : i < 15) :
    1095 ≤ orbit i 1095 ∧ 2^15 ≤ weight i 1095 * 2^(15-i) := by
  interval_cases i <;> decide +kernel

end CollatzDyadic0145Aux

theorem Conjectures.Collatz.DyadicDescent0145Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 1095+32768*q; F 15 n = 659+19683*q ∧ F 15 n < n ∧ (∀ i : Nat, i < 15 → n ≤ F i n)) := by
  intro T F q
  have hPow : (2:ℕ)^15 = 32768 := by decide
  have h := CollatzDyadic0145Aux.first_drop 15 1095 659 19683
    CollatzDyadic0145Aux.endpoint CollatzDyadic0145Aux.endpoint_weight
    (by decide) (by decide) CollatzDyadic0145Aux.early q
  dsimp only [T, F]
  simpa only [hPow, CollatzDyadic0145Aux.orbit, CollatzDyadic0145Aux.step] using h
