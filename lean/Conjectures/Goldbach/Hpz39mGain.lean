import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz39mGain : (by
  classical
  exact
    ∀ (T : Finset ℕ) (r : ℕ → ℕ),
      let M := ∑ t ∈ T, r t
      let A := ∑ t ∈ T, (r t)^2
      let B := ∑ t ∈ T, (r t)^3
      let C := ∑ t ∈ T, (r t)^4
      let D := A*C-B^2
      0 < D → A^2 < M*B ∧
        (T.filter (fun t => r t = 0)).card*A*D + M^2*D + (M*B-A^2)^2 ≤ T.card*A*D) := by
  classical
  intro T r M A B C D hd
  have hd' : B^2 < A*C := by unfold D at hd; omega
  have ha : 0 < A := Nat.pos_of_mul_pos_right (by omega : 0 < A*C)
  have hm : 0 < M := by
    by_contra! h
    have ht : M = 0 := by omega
    have hz := Finset.sum_eq_zero_iff_of_nonneg (s:=T) (f:=r) (fun i _ => Nat.zero_le _)|>.mp ht
    have he : A = 0 := sum_eq_zero (fun i hi => by simp [hz i hi])
    omega
  have hpos : A^2 < M*B := by
    by_contra! h
    let v := fun i => (r i:ℤ)*((M:ℤ)*r i-A)^2
    have hv : ∑ i ∈ T, v i =
        (M:ℤ)^2*B-2*M*A*A+(A:ℤ)^2*M := by
      calc
        _ = ∑ i ∈ T, ((M:ℤ)^2*(r i:ℤ)^3-2*M*A*(r i:ℤ)^2+(A:ℤ)^2*r i) :=
          sum_congr rfl (fun i _ => by unfold v;ring)
        _ = _ := by
          rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum]
          unfold M A B
          push_cast
          ring
    have hh : (M:ℤ)*B ≤ (A:ℤ)^2 := by exact_mod_cast h
    have hn (i) (_ : i ∈ T) : 0 ≤ v i := by unfold v;positivity
    have hz : ∑ i ∈ T, v i = 0 := by
      apply le_antisymm _ (sum_nonneg hn)
      rw [hv]
      nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℤ) M)]
    have he (i) (hi : i ∈ T) : M*r i = A ∨ r i = 0 := by
      have := (sum_eq_zero_iff_of_nonneg hn).mp hz i hi
      unfold v at this
      rcases mul_eq_zero.mp this with hu|hu
      · right;exact_mod_cast hu
      left
      have := sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
      exact_mod_cast this
    have hb : M*B = A*A := by
      change M*(∑ i ∈ T, (r i)^3) = A*(∑ i ∈ T, (r i)^2)
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      rcases he i hi with hu|hu
      · rw [← hu];ring
      simp [hu]
    have hc : M*C = A*B := by
      change M*(∑ i ∈ T, (r i)^4) = A*(∑ i ∈ T, (r i)^3)
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      rcases he i hi with hu|hu
      · rw [← hu];ring
      simp [hu]
    have := Nat.mul_lt_mul_of_pos_left hd' hm
    nlinarith only [this,congrArg (fun t => t*B) hb,congrArg (fun t => A*t) hc]
  refine ⟨hpos,?_⟩
  let P := (M:ℤ)*C-A*B
  let Q := (M:ℤ)*B-(A:ℤ)^2
  let F := fun i => ((D:ℤ)-P*r i+Q*(r i:ℤ)^2)^2
  have hf : ∑ i ∈ T, F i = (T.card:ℤ)*D^2-2*D*P*M+
      (P^2+2*D*Q)*A-2*P*Q*B+Q^2*C := by
    calc
      _ = ∑ i ∈ T, ((D:ℤ)^2-2*D*P*r i+(P^2+2*D*Q)*(r i:ℤ)^2-
          2*P*Q*(r i:ℤ)^3+Q^2*(r i:ℤ)^4) :=
        sum_congr rfl (fun i _ => by unfold F;ring)
      _ = _ := by
        simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
        unfold M A B C
        push_cast
        ring
  have hl : ((T.filter (fun i => r i = 0)).card:ℤ)*D^2 ≤ ∑ i ∈ T, F i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i => r i = 0) T)
      (fun i _ _ => show 0 ≤ F i by unfold F;positivity))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => by simp [F,(mem_filter.mp hi).2]
  rw [hf] at hl
  apply Int.ofNat_le.mp
  push_cast
  rw [Int.ofNat_sub hpos.le]
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℤ) by exact_mod_cast hd)
  have ht := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℤ) A)
  unfold P Q at ht
  unfold D at ht ⊢
  rw [Int.ofNat_sub hd'.le] at ht ⊢
  push_cast at ht ⊢
  linarith only [ht]
