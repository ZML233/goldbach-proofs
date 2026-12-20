import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz44mOffset : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (u v : ℕ → ℚ) (N H s : ℕ), 0 < H →
      (∑ t ∈ Finset.range (N+1),
        (∑ a ∈ P.filter (fun a => a ≤ t ∧ t < a+H), u a) *
        (∑ b ∈ Q.filter (fun b => b+t+s ≤ N ∧ N < b+t+s+H), v b)) =
      ∑ a ∈ P, ∑ b ∈ Q,
        let x := N+1-(a+b+s)
        u a * v b * ((2 * min x H - min x (2*H) : ℕ) : ℚ)) := by
  classical
  intro P Q u v N H s hh
  let F (a b t : ℕ) := a ≤ t ∧ t < a+H ∧ b+t+s ≤ N ∧ N < b+t+s+H
  have line (t : ℕ) :
      (∑ a ∈ P.filter (fun a => a ≤ t ∧ t < a+H), u a) *
      (∑ b ∈ Q.filter (fun b => b+t+s ≤ N ∧ N < b+t+s+H), v b) =
      ∑ a ∈ P, ∑ b ∈ Q, if F a b t then u a * v b else 0 := by
    simp only [sum_mul,mul_sum,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    simp only [F]
    split_ifs <;> first | rfl | omega | simp
  simp_rw [line]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have he : (range (N+1)).filter (F a b) =
      Ico (max a (N+1-(b+s+H))) (min (a+H) (N+1-(b+s))) := by
    ext t
    simp only [mem_filter,mem_range,F,mem_Ico]
    omega
  rw [he,Nat.card_Ico]
  congr 2
  omega
