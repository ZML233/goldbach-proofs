import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz68sBlind : (by
  classical
  exact
    ∀ (D : Finset ℤ) (h : ℕ) (t : ℤ) (P : ℤ → ℝ) (m : ℝ)
        (x y : ℤ → ℕ → ℝ) (a b : ℤ → ℝ),
      let I := Finset.range (h+1)
      0 ≤ m → (∀ u : ℤ, P u ≤ P (u+1)+1) →
      (∀ d ∈ D, (∀ i ∈ I, 0 ≤ x d i ∧ 0 ≤ y d i) ∧
        (∑ i ∈ I, x d i) = m ∧ (∑ i ∈ I, y d i) = m ∧ |a d| ≤ m^2 ∧ |b d| ≤ m^2) →
      let C := fun d => ∑ i ∈ I, (i : ℝ)*(x d i-y d i)
      let L := fun (d u : ℤ) => ∑ i ∈ I, (x d i*P (u-i) - y d i*P (u-d-i))
      let R := fun d => max |2*L d (t+h)+a d| |2*L d t+b d|
      let B := fun d => 2*m*(|P t|-h) + 2*(if 0 ≤ P t then C d else -C d) - m^2
      (∑ d ∈ D, (max 0 (B d-R d))^2) ≤
        4*m^2 * ∑ d ∈ D, (P (if 0 ≤ P t then t+h-d else t-h-d))^2) := by
  classical
  have centroid :
    ∀ (h : ℕ) (t d : ℤ) (x y : ℕ → ℝ) (P : ℤ → ℝ),
      let I := Finset.range (h+1)
      (∀ u : ℤ, P u ≤ P (u+1)+1) → (∀ i ∈ I, 0 ≤ x i ∧ 0 ≤ y i) →
      (∑ i ∈ I, x i) = (∑ i ∈ I, y i) →
      let m := ∑ i ∈ I, x i
      let C := ∑ i ∈ I, (i : ℝ)*(x i-y i)
      let L := fun u : ℤ => ∑ i ∈ I, (x i*P (u-i) - y i*P (u-d-i))
      m*(P t-P (t+h-d)-h)+C ≤ L (t+h) ∧ L t ≤ m*(P t-P (t-h-d)+h)+C := by
    intro h t d x y P I step non mass m C L
    have shift (u : ℤ) (k : ℕ) : P u ≤ P (u+k)+k := by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        rw [← add_assoc u]
        linarith [step (u+k)]
    have low (i) (hi : i ∈ I) :
        x i * (P t-h) - y i * P (t+h-d) + i*(x i-y i) ≤
        x i*P (t+h-i) - y i*P (t+h-d-i) := by
      obtain ⟨l,r⟩ := non i hi
      have a := shift t (h-i)
      have e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Nat.cast_sub e,Nat.cast_sub e,← add_sub_assoc t] at a
      have b := shift (t+h-d-i) i
      rw [sub_add_cancel] at b
      linarith [mul_le_mul_of_nonneg_left a l,mul_le_mul_of_nonneg_left b r]
    have high (i) (hi : i ∈ I) :
        x i*P (t-i) - y i*P (t-d-i) ≤
        x i * P t - y i * (P (t-h-d)-h) + i*(x i-y i) := by
      obtain ⟨l,r⟩ := non i hi
      have a := shift (t-i) i
      rw [sub_add_cancel] at a
      have b := shift (t-h-d) (h-i)
      have e := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [Nat.cast_sub e,Nat.cast_sub e,show t-h-d+((h:ℤ)-i)=t-d-i by omega] at b
      linarith [mul_le_mul_of_nonneg_left a l,mul_le_mul_of_nonneg_left b r]
    have a := Finset.sum_le_sum low
    have b := Finset.sum_le_sum high
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,← mass] at a b
    unfold C L m
    simp only [Finset.sum_sub_distrib]
    constructor <;> linarith
  intro D h t P m x y a b I hm step data C L R B
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨nn,u,v,aa,bb⟩ := data d hd
  have e := centroid h t d (x d) (y d) P step nn (u.trans v.symm)
  change (∑ i ∈ I, x d i)*(P t-P (t+h-d)-h)+C d ≤ L d (t+h) ∧
      L d t ≤ (∑ i ∈ I, x d i)*(P t-P (t-h-d)+h)+C d at e
  rw [u] at e
  let z := P (if 0 ≤ P t then t+h-d else t-h-d)
  have l : B d-R d ≤ 2*m*|z| := by
    by_cases k : 0 ≤ P t
    · have l : 2*L d (t+h)+a d ≤ R d := (le_abs_self _).trans (le_max_left _ _)
      have w := mul_le_mul_of_nonneg_left (le_abs_self (P (t+h-d))) hm
      simp only [B,z,k,ite_true,abs_of_nonneg k]
      linarith [e.1,(abs_le.mp aa).1]
    have l : -(2*L d t+b d) ≤ R d := (neg_le_abs _).trans (le_max_right _ _)
    have w := mul_le_mul_of_nonneg_left (neg_le_abs (P (t-h-d))) hm
    simp only [B,z,k,ite_false,abs_of_neg (lt_of_not_ge k)]
    linarith [e.2,(abs_le.mp bb).2]
  have p := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm) (abs_nonneg z)
  have r := pow_le_pow_left₀ (le_max_left _ _) (max_le p l) 2
  rw [mul_pow,mul_pow,sq_abs] at r
  norm_num at r
  exact r
