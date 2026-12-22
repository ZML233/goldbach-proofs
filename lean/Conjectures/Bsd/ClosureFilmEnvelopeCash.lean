import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Bsd.ClosureFilmEnvelopeCash : (by classical exact ∀ (p : ℕ) [Fact p.Prime] (B k b slots : ℕ), ∃ C : ℕ, ∀ r N d : ℕ, N ≤ B * p ^ r → d ≤ k * N → ∃ H : ℕ, N ^ 10 ≤ 2 ^ H ∧ (d * (H + 1) ^ b + (1 + N * 29 + d)) * slots ≤ C * p ^ r * (r + 1) ^ C) := by
  intro p hp B k b slots
  let K := (B+p)*10+1
  let M := 1+B*29+k*B
  let L := (k*B*K^b+M)*slots
  refine ⟨L+b, ?_⟩
  intro r N d hn hd
  let H := (B+p*r)*10
  refine ⟨H, ?_, ?_⟩
  · have h : N ≤ 2 ^ (B+p*r) := by
      rw [pow_add, pow_mul]
      exact hn.trans (Nat.mul_le_mul (Nat.lt_two_pow_self).le
        (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le r))
    dsimp [H]
    rw [pow_mul]
    exact Nat.pow_le_pow_left h 10
  have hp1 : 1 ≤ p^r := Nat.pow_pos hp.out.pos
  have hr1 : 1 ≤ (r+1)^b := Nat.pow_pos (Nat.succ_pos _)
  have hh : H+1 ≤ K*(r+1) := by
    dsimp [H, K]
    nlinarith [Nat.zero_le (B*r)]
  have hd' : d ≤ k*B*p^r := by
    rw [Nat.mul_assoc]
    exact hd.trans (Nat.mul_le_mul_left _ hn)
  have main : d * (H+1)^b ≤ (k*B*K^b)*p^r*(r+1)^b := by
    calc
      _ ≤ (k*B*p^r)*(K*(r+1))^b := Nat.mul_le_mul hd' (Nat.pow_le_pow_left hh _)
      _ = _ := by rw [mul_pow]; ring
  have rest : 1+N*29+d ≤ M*p^r*(r+1)^b := by
    calc
      _ ≤ p^r + (B*p^r)*29 + k*B*p^r :=
        Nat.add_le_add (Nat.add_le_add hp1 (Nat.mul_le_mul_right _ hn)) hd'
      _ = M*p^r := by dsimp [M]; ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ hr1
  calc
    _ ≤ ((k*B*K^b)*p^r*(r+1)^b + M*p^r*(r+1)^b)*slots :=
      Nat.mul_le_mul_right _ (Nat.add_le_add main rest)
    _ = L*p^r*(r+1)^b := by dsimp [L]; ring
    _ ≤ (L+b)*p^r*(r+1)^(L+b) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left _ _))

