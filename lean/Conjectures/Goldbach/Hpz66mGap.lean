import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz66mGap : (by
  classical
  exact
    ∀ (K m : ℕ) (z : ℂ), 0 < K → 0 < m →
      let c := fun (j : ℕ) => (-1 : ℂ)^j * (Nat.choose (K+j-1) j : ℂ) *
        (Nat.choose (K+m-1) (m-1-j) : ℂ)
      1 - (∑ j ∈ Finset.range m, c j * z^(K+j)) =
        (1-z)^m * ∑ i ∈ Finset.range K, (Nat.choose (m+i-1) i : ℂ) * z^i) := by
  classical
  intro K m z hK hm
  clear hm
  let q := fun (m i : ℕ) => (Nat.choose (m+i-1) i : ℂ)
  let A := fun (m j : ℕ) => (-1:ℂ)^j * (Nat.choose (K+j-1) j : ℂ) *
    (Nat.choose (K+m-1) (m-1-j) : ℂ) * z^(K+j)
  let B := fun m j => (Nat.choose (K+m-1) m : ℂ) * z^K * ((-z)^j * (1:ℂ)^(m-j) * (Nat.choose m j : ℂ))
  have recur (m k : ℕ) :
      (1-z)*(∑ i ∈ Finset.range (k+1), q (m+1) i*z^i) =
        (∑ i ∈ Finset.range (k+1), q m i*z^i) - q (m+1) k*z^(k+1) := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have e : q (m+1) (k+1) = q m (k+1)+q (m+1) k := by
        unfold q
        rw [show m+1+(k+1)-1=m+k+1 by omega,show m+(k+1)-1=m+k by omega,
          show m+1+k-1=m+k by omega,Nat.choose_succ_succ]
        push_cast
        ring
      rw [Finset.sum_range_succ _ (k+1),Finset.sum_range_succ (fun i => q m i*z^i) (k+1),mul_add,ih,e,pow_succ z (k+1)]
      ring
  have delta (m : ℕ) :
      (∑ j ∈ Finset.range (m+1), A (m+1) j) = (∑ j ∈ Finset.range m, A m j) +
        (Nat.choose (K+m-1) m : ℂ)*z^K*(1-z)^m := by
    have exp : (∑ j ∈ Finset.range (m+1), B m j) =
        (Nat.choose (K+m-1) m : ℂ)*z^K*(1-z)^m := by
      unfold B
      rw [← Finset.mul_sum,show (1:ℂ)-z= -z+1 by ring,add_pow]
    rw [← exp,Finset.sum_range_succ,Finset.sum_range_succ,← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have l := Finset.mem_range.mp hj
      have e : (Nat.choose (K+m-1) m:ℂ) * (Nat.choose m j : ℂ) =
          (Nat.choose (K+j-1) j:ℂ)*(Nat.choose (K+m-1) (m-j):ℂ) := by
        norm_cast
        rw [show Nat.choose m j = Nat.choose m (m-j) from (Nat.choose_symm l.le).symm,
          Nat.choose_mul (Nat.sub_le m j),show K+m-1-(m-j)=K+j-1 by omega,show m-(m-j)=j by omega,mul_comm]
      have e2 : Nat.choose (K+(m+1)-1) (m+1-1-j) =
          Nat.choose (K+m-1) (m-j)+Nat.choose (K+m-1) (m-1-j) := by
        rw [show K+(m+1)-1=(K+m-1)+1 by omega,show m+1-1-j=m-1-j+1 by omega,Nat.choose_succ_succ,
          show (m-1-j).succ=m-j by omega,add_comm]
      unfold A B
      rw [e2,neg_pow,pow_add,one_pow]
      push_cast
      linear_combination -((-1:ℂ)^j*z^K*z^j)*e
    unfold A B
    rw [neg_pow,pow_add]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.choose_zero_right,Nat.choose_self,Nat.cast_one,one_pow]
    ring
  change 1-(∑ j ∈ Finset.range m, A m j) = (1-z)^m * ∑ i ∈ Finset.range K, q m i*z^i
  induction m with
  | zero =>
    have e : (∑ i ∈ Finset.range K, q 0 i*z^i) = 1 := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hK)]
      · simp [q]
      intro i _ h
      simp [q,Nat.choose_eq_zero_of_lt (show i-1 < i by omega)]
    simp [e]
  | succ m ih =>
    have r := recur m (K-1)
    rw [Nat.sub_add_cancel hK] at r
    have a : q (m+1) (K-1) = Nat.choose (K+m-1) m := by
      unfold q
      rw [show m+1+(K-1)-1=K+m-1 by omega,Nat.choose_symm_of_eq_add (show K+m-1=K-1+m by omega)]
    rw [a] at r
    rw [delta,pow_succ,mul_assoc ((1-z)^m),r,sub_add_eq_sub_sub,ih]
    ring
