import Mathlib



theorem Conjectures.TwinPrimes.OddmarkSquareBinomial : (by
  classical
  exact ∀ (N m k : ℕ), 2 ≤ m → m + 2*k ≤ N →
      (N-2*k+m-2).choose (2*m-2) + (N-2*k+m-2).choose (2*m-3) ≤
        (2*N+1) * N.choose m * 2^(N-m)) := by
  intro N m k hm hk
  let b := 2*m-2
  have step (t : ℕ) :
      (b+1+t).choose b ≤ (2*N+1) * (m+t).choose m * 2^t := by
    induction t with
    | zero =>
      rw [Nat.add_zero (b+1),Nat.add_zero m,Nat.choose_succ_self_right,Nat.choose_self,
        pow_zero,mul_one,mul_one]
      unfold b;omega
    | succ t ih =>
      have ha := Nat.choose_mul_succ_eq (b+1+t) b
      have hb := Nat.choose_mul_succ_eq (m+t) m
      rw [show b+1+t+1-b=t+2 by omega] at ha
      rw [show m+t+1-m=t+1 by omega] at hb
      rw [← add_assoc,← add_assoc m,pow_succ]
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos t)
      calc
        _ ≤ (b+1+t+1).choose b * (t+2) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := ha.symm
        _ ≤ (2*N+1) * (m+t).choose m * 2^t * (2*(m+t+1)) :=
          Nat.mul_le_mul ih (by unfold b;omega)
        _ = (2*N+1) * ((m+t).choose m * (m+t+1)) * (2^t * 2) := by ring
        _ = _ := by rw [hb,Nat.succ_eq_add_one];ring
  change (N-2*k+m-2).choose b + _ ≤ _
  have he : (N-2*k+m-2).choose b + (N-2*k+m-2).choose (2*m-3) =
      (N-2*k+m-2+1).choose b := by
    rw [show b = (2*m-3).succ by unfold b;omega,add_comm,Nat.choose_succ_succ]
  rw [he]
  have hu := step (N-m)
  rw [Nat.add_sub_of_le (by omega : m ≤ N)] at hu
  exact (Nat.choose_le_choose _ (show N-2*k+m-2+1 ≤ b+1+(N-m) by unfold b;omega)).trans hu
