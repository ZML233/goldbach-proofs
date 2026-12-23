import Mathlib

theorem Conjectures.CenterManuscripts.FractionModThree : (by
  classical
  exact ∀ n m : ℕ, (fun n m : ℕ => 0 < m ∧ ¬10 ∣ m ∧ ∃ x k : ℕ, 10^k ≤ x ∧ ¬10 ∣ x ∧ n*x=m*10^k ∧ (Nat.digits 10 x).Perm (Nat.digits 10 m ++ Nat.digits 10 n)) n m → n % 3 ≠ 1) := by
  intro n m h
  obtain ⟨hm, h10m, x, k, hk, h10x, hmul, hperm⟩ := h
  intro hn3
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have eqZ : ∀ a b : ℕ, a ≡ b [MOD 3] ↔ (a : ZMod 3) = (b : ZMod 3) := fun a b => (ZMod.natCast_eq_natCast_iff a b 3).symm
  have hzx : (x : ZMod 3) = (((Nat.digits 10 x).sum : ℕ) : ZMod 3) := (eqZ x _).mp (Nat.modEq_three_digits_sum x)
  have hzm : (m : ZMod 3) = (((Nat.digits 10 m).sum : ℕ) : ZMod 3) := (eqZ m _).mp (Nat.modEq_three_digits_sum m)
  have hzn : (n : ZMod 3) = (((Nat.digits 10 n).sum : ℕ) : ZMod 3) := (eqZ n _).mp (Nat.modEq_three_digits_sum n)
  have hzn1 : (n : ZMod 3) = 1 := (eqZ n 1).mp (by simpa [Nat.ModEq] using hn3)
  have h10z : ((10^k : ℕ) : ZMod 3) = 1 := by
    push_cast
    have h3 : (3 : ZMod 3) = 0 := CharP.cast_eq_zero (ZMod 3) 3
    have h10 : (10 : ZMod 3) = 1 := by linear_combination 3 * h3
    rw [h10, one_pow]
  have hmulz : (n : ZMod 3) * (x : ZMod 3) = (m : ZMod 3) * ((10^k : ℕ) : ZMod 3) := by
    exact_mod_cast congrArg (fun v : ℕ => (v : ZMod 3)) hmul
  rw [hzn1, h10z, one_mul, mul_one, hzx, hzm] at hmulz
  have hsumz : (((Nat.digits 10 x).sum : ℕ) : ZMod 3) = (((Nat.digits 10 m).sum : ℕ) : ZMod 3) + (((Nat.digits 10 n).sum : ℕ) : ZMod 3) := by
    rw [← Nat.cast_add, ← List.sum_append, ← hperm.sum_eq]
  have hSn0 : (((Nat.digits 10 n).sum : ℕ) : ZMod 3) = 0 := by linear_combination hmulz - hsumz
  have hgoal : (1 : ZMod 3) = 0 := by linear_combination -hzn1 + hzn + hSn0
  exact (by norm_num : (1 : ZMod 3) ≠ 0) hgoal
