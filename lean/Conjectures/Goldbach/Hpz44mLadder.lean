import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz44mLadder : (by
  classical
  exact
    ∀ (P Q : Finset ℕ) (u v : ℕ → ℚ) (N J : ℕ) (H m : ℕ → ℕ),
      H 0 = 1 → (∀ i < J, 2 ≤ m i ∧ H (i+1) = m i * H i) → N < H J →
      let R := fun h s : ℕ => (∑ t ∈ Finset.range (N+1),
        (∑ a ∈ P.filter (fun a => a ≤ t ∧ t < a+h), u a) *
        (∑ b ∈ Q.filter (fun b => b+t+s ≤ N ∧ N < b+t+s+h), v b)) / (h : ℚ)
      (∑ a ∈ P, ∑ b ∈ Q.filter (fun b => a+b ≤ N), u a * v b) =
        R (H J) 0 + ∑ i ∈ Finset.range J, ∑ j ∈ Finset.range (m i-1),
          ((m i-1-j : ℕ) : ℚ) / (m i : ℚ) * R (H i) (j * H i)) := by
  classical
  intro P Q u v N J H m h0 hm hJ R
  let W := fun (h y : ℕ) => 2 * min y h - min y (2*h)
  have rad (H : ℕ) (r x : ℕ) :
      (∑ j ∈ Finset.range r, (r-j)*W H (x-j*H)) +
        min x ((r+1)*H) = (r+1) * min x H := by
    induction r generalizing x with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ']
      have eq : (∑ j ∈ Finset.range r, (r+1-(j+1))*W H (x-(j+1)*H)) =
          ∑ j ∈ Finset.range r, (r-j)*W H (x-H-j*H) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Nat.succ_sub_succ_eq_sub, Nat.add_mul, one_mul, Nat.sub_sub, Nat.add_comm H]
      have t : min x ((r+1+1)*H) = min x H + min (x-H) ((r+1)*H) := by
        rw [Nat.add_mul (r+1) 1, one_mul]
        omega
      have w : W H x + min (x-H) H = min x H := by unfold W; omega
      have p := congrArg (fun z => (r+1) * z) w
      change (r+1) * (W H x + min (x-H) H) = (r+1) * min x H at p
      rw [Nat.mul_add] at p
      rw [eq,t,Nat.add_mul (r+1) 1 (min x H), one_mul]
      simp only [Nat.sub_zero,zero_mul]
      have := ih (x-H)
      omega
  have off (h s : ℕ) :
      R h s = (∑ a ∈ P, ∑ b ∈ Q, u a * v b * (W h (N+1-(a+b+s)) : ℚ)) / h := by
    unfold R
    congr 1
    have t (i : ℕ) :
        (∑ a ∈ P.filter (fun a => a ≤ i ∧ i < a+h), u a) *
        (∑ b ∈ Q.filter (fun b => b+i+s ≤ N ∧ N < b+i+s+h), v b) =
        ∑ a ∈ P, ∑ b ∈ Q, if (a ≤ i ∧ i < a+h) ∧ (b+i+s ≤ N ∧ N < b+i+s+h)
          then u a * v b else 0 := by
      rw [Finset.sum_filter,Finset.sum_filter,Finset.sum_mul]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp_all only [mul_zero,zero_mul] <;> grind
    rw [Finset.sum_congr rfl (fun i _ => t i),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have e : (Finset.range (N+1)).filter (fun i => (a ≤ i ∧ i < a+h) ∧
        (b+i+s ≤ N ∧ N < b+i+s+h)) =
        Finset.Ico (max a (N+1-(b+s+h))) (min (a+h) (N+1-(b+s))) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      omega
    rw [← Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,Nat.card_Ico,mul_comm]
    congr 2
    unfold W
    omega
  let V := fun h : ℕ => ∑ a ∈ P, ∑ b ∈ Q, u a * v b * (min (N+1-(a+b)) h : ℕ) / (h : ℚ)
  have hp (i : ℕ) (hi : i ≤ J) : 0 < H i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [(hm i hi).2]
      exact Nat.mul_pos (by have := (hm i hi).1; omega) (ih (by omega))
  have one : V (H 0) = ∑ a ∈ P, ∑ b ∈ Q.filter (fun b => a+b ≤ N), u a * v b := by
    rw [h0]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases e : a+b ≤ N
    · simp [e,show min (N+1-(a+b)) 1 = 1 by omega]
    · simp [e,show N+1-(a+b) = 0 by omega]
  have last : V (H J) = R (H J) 0 := by
    rw [off]
    unfold V
    simp only [div_eq_mul_inv,Finset.sum_mul,Nat.add_zero]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [show W (H J) (N+1-(a+b)) = min (N+1-(a+b)) (H J) by unfold W; omega]
  rw [← one, ← last]
  have step (i : ℕ) (hi : i ∈ Finset.range J) :
      V (H i) - V (H (i+1)) = ∑ j ∈ Finset.range (m i-1),
        ((m i-1-j : ℕ) : ℚ) / (m i : ℚ) * R (H i) (j * H i) := by
    have ii := Finset.mem_range.mp hi
    obtain ⟨mi,eh⟩ := hm i ii
    rw [eh]
    simp only [V,off,div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    let x := N+1-(a+b)
    have r := rad (H i) (m i-1) x
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m i)] at r
    have rr := congrArg (Nat.cast : ℕ → ℚ) r
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum] at rr
    have hn : (H i : ℚ) ≠ 0 := by exact_mod_cast (hp i ii.le).ne'
    have mn : (m i : ℚ) ≠ 0 := by exact_mod_cast (show m i ≠ 0 by omega)
    let c := u a * v b / ((m i : ℚ) * H i)
    trans c * ∑ j ∈ Finset.range (m i-1), ((m i-1-j : ℕ) : ℚ) * (W (H i) (x-j*H i) : ℚ)
    · rw [eq_sub_of_add_eq rr]
      unfold c x
      push_cast
      field_simp
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold c x
      rw [Nat.sub_sub (N+1) (a+b) (j*H i)]
      ring
  rw [← Finset.sum_congr rfl step,Finset.sum_range_sub']
  ring
