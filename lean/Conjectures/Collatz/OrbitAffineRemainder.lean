import Mathlib

-- Polson and Sokolov, CollatzProved.lean, affine and B2.
-- Independent proof using the parity recurrence and a zero-remainder invariant.
namespace OrbitRemainder

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3*x+1)/2
def F (k x : Nat) : Nat := Nat.rec x (fun _ y => T y) k
def U (k x : Nat) : Nat := Nat.rec 0 (fun i a => a + F i x % 2) k
def A (k x : Nat) : Nat := Nat.rec 0 (fun i a => if F i x % 2 = 0 then a else 3*a + 2^i) k

theorem dataAt (k x : Nat) :
    2^k * F k x = 3^(U k x) * x + A k x ∧ (U k x = 0 ↔ A k x = 0) := by
  induction k with
  | zero => simp [show F 0 x = x from rfl, show U 0 x = 0 from rfl, show A 0 x = 0 from rfl]
  | succ k ih =>
    obtain ⟨heq, hz⟩ := ih
    have kU : U (k+1) x = U k x + F k x % 2 := rfl
    have kA : A (k+1) x = if F k x % 2 = 0 then A k x else 3*A k x + 2^k := rfl
    rw [kU,kA,pow_succ,mul_assoc]
    by_cases h : F k x % 2 = 0
    · have he : 2 * F (k+1) x = F k x := by
        change 2 * T (F k x) = _
        unfold T
        rw [ite_eq_left h]
        omega
      rw [he, ite_eq_left h, h, Nat.add_zero]
      exact ⟨heq,hz⟩
    · have ho : 2 * F (k+1) x = 3*F k x+1 := by
        change 2 * T (F k x) = _
        unfold T
        rw [ite_eq_right h]
        omega
      rw [ho, ite_eq_right h, show F k x % 2 = 1 by omega, pow_succ]
      constructor
      · linarith only [heq]
      · have h2 : 0 < 2^k := by positivity
        omega

theorem remainder (k x : Nat) :
    2^k * F k x = 3^(U k x) * x + A k x ∧ (0 < U k x → 0 < A k x) := by
  obtain ⟨heq,hz⟩ := dataAt k x
  exact ⟨heq, by omega⟩

end OrbitRemainder

theorem Conjectures.Collatz.OrbitAffineRemainder : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; let U := fun k x : Nat => Nat.rec 0 (fun i a => a + F i x % 2) k; let A := fun k x : Nat => Nat.rec 0 (fun i a => if F i x % 2 = 0 then a else 3*a + 2^i) k; ∀ k x : Nat, 2^k * F k x = 3^(U k x) * x + A k x ∧ (0 < U k x → 0 < A k x)) := by
  exact OrbitRemainder.remainder
