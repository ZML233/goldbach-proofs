import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.Core

namespace GN06.Fast

/-- Product of the integers in the half-open interval [a,a+2^h). -/
def product (a : ℕ) : ℕ → ℕ
  | 0 => a
  | h+1 => product a h * product (a+2^h) h

theorem dvd_product {d a h : ℕ} (hl : a ≤ d) (hu : d < a+2^h) :
    d ∣ product a h := by
  induction h generalizing a with
  | zero =>
    rw [pow_zero] at hu
    rw [product, show a = d by omega]
  | succ h ih =>
    rw [product]
    rw [pow_succ] at hu
    by_cases hm : d < a+2^h
    · exact dvd_mul_of_dvd_left (ih hl hm) _
    · exact dvd_mul_of_dvd_right (ih (le_of_not_gt hm) (by omega)) _

/-- The default value is lazy under kernel reduction. Coprime blocks can be skipped. -/
def search (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, last => if n % a = 0 then a else last
  | h+1, last =>
    if Nat.gcd n (product a (h+1)) = 1 then last else
      search n a h (search n (a+2^h) h last)

theorem search_spec {n a : ℕ} (ha : 2 ≤ a) (hn : a ≤ n.minFac) (h last : ℕ) :
    search n a h last = if n.minFac < a + 2^h then n.minFac else last := by
  induction h generalizing a last with
  | zero =>
    rw [search, pow_zero]
    by_cases hd : n % a = 0
    · have hm := Nat.minFac_le_of_dvd ha (Nat.dvd_of_mod_eq_zero hd)
      rw [ite_eq_left hd, ite_eq_left (by omega : n.minFac < a + 1)]
      omega
    · have hne : n.minFac ≠ a := by
        intro he
        apply hd
        rw [← he]
        exact Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _)
      rw [ite_eq_right hd, ite_eq_right (by omega : ¬n.minFac < a + 1)]
  | succ h ih =>
    rw [search]
    by_cases hc : Nat.gcd n (product a (h+1)) = 1
    · have hu : ¬n.minFac < a + 2^(h+1) := by
        intro hu
        have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (dvd_product hn hu)
        rw [hc, Nat.dvd_one] at hd
        omega
      rw [ite_eq_left hc, ite_eq_right hu]
    rw [ite_eq_right hc, ih ha hn, pow_succ]
    by_cases hm : n.minFac < a + 2^h
    · rw [ite_eq_left hm, ite_eq_left (by omega : n.minFac < a + 2^h * 2)]
    · rw [ite_eq_right hm, ih (a := a+2^h) (ha.trans (Nat.le_add_right _ _)) (le_of_not_gt hm),
        show a + 2^h + 2^h = a + 2^h * 2 by omega]

/-- Exact on every natural number, including those outside the fast branch. -/
def factorAt (h n : ℕ) : ℕ :=
  if 2 ≤ n ∧ n < (2+2^h)^2 then search n 2 h n else n.minFac

theorem factorAt_eq (h n : ℕ) : factorAt h n = n.minFac := by
  unfold factorAt
  split
  · rename_i hn
    have hl := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    rw [search_spec (by decide) hl]
    split
    · rfl
    · rename_i hm
      have hp : n.Prime := by
        by_contra hc
        have hu := Nat.minFac_sq_le_self (by omega : 0 < n) hc
        have ht := Nat.pow_le_pow_left (le_of_not_gt hm) 2
        omega
      exact hp.minFac_eq.symm
  · rfl

def factor (n : ℕ) : ℕ :=
  factorAt (if n < 65536 then 8 else if n < 262144 then 9 else 14) n

theorem factor_eq (n : ℕ) : factor n = n.minFac := factorAt_eq _ _

def prime (z : ℕ) : Prop := 2 ≤ z ∧ factor z = z
instance (z : ℕ) : Decidable (prime z) := by unfold prime; infer_instance

theorem prime_iff (z : ℕ) : prime z ↔ z.Prime := by
  rw [prime, factor_eq, Nat.prime_def_minFac]

def goal (n x : ℕ) := prime x ∧ prime (n-x)
instance (n x : ℕ) : Decidable (goal n x) := by unfold goal; infer_instance

theorem goal_iff (n x : ℕ) : goal n x ↔ Good n x := by
  simp only [goal, prime_iff, Good]

def move (n x i : ℕ) :=
  let z := if i < 4 then x else n-x
  let d := factor z
  let h := if i % 2 = 0 then d-1 else d+1
  let y := if i % 4 < 2 then x-h else x+h
  if prime z ∨ ¬ Valid n y then x else y

theorem move_eq (n x i : ℕ) : move n x i = jump n x i := by
  simp only [move, jump, prime_iff, factor_eq]

end GN06.Fast
