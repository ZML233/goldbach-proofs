import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz67sSlope : (by
  classical
  exact
    ∀ (n r : ℕ) (a C : ℝ) (h : ℕ → ℝ),
      2 ≤ n → 1 ≤ r → r ≤ n → 0 ≤ a → 0 ≤ C → 0 ≤ h n →
      (∀ k, r ≤ k → k < n → h (k+1) + a ≤ h k) →
      let c := fun k : ℕ => (-1 : ℝ)^k * (Nat.choose n k : ℝ)
      (∀ j ∈ Finset.Icc r n, |∑ k ∈ Finset.Icc r j, c k| ≤ C) →
      |(∑ k ∈ Finset.Icc r n, c k * h k) -
        (-1 : ℝ)^r * (n : ℝ) * (Nat.choose (n-2) (r-1) : ℝ) * a| ≤
        C * (h r - ((n-r : ℕ) : ℝ)*a)) := by
  classical
  intro n r a C h hn hr rn _ cpos endh step c prefixBd
  let T := fun k => (-1:ℝ)^k*n*(Nat.choose (n-2) (k-1):ℝ)
  have diff (k) (hk : 1 ≤ k) : c k * ((n-k:ℕ):ℝ) = T k - T (k+1) := by
    have e := Nat.choose_mul_succ_eq (n-1) k
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at e
    have u : Nat.choose (n-1) k = Nat.choose (n-2) (k-1) + Nat.choose (n-2) k := by
      simpa only [show (n-2).succ=n-1 by omega,show (k-1).succ=k by omega] using Nat.choose_succ_succ (n-2) (k-1)
    unfold T c
    rw [mul_assoc,← Nat.cast_mul,← e,u,Nat.cast_mul,Nat.cast_add,pow_succ,Nat.add_sub_cancel]
    ring
  have basic (k) (l : r ≤ k) :
      (∑ i ∈ Finset.Icc r k, c i*((n-i:ℕ):ℝ)) = T r-T (k+1) := by
    induction k, l using Nat.le_induction with
    | base => simpa using diff r hr
    | succ k l ih =>
      rw [show Finset.Icc r (k+1) = insert (k+1) (Finset.Icc r k) by
        ext i
        simp
        omega,Finset.sum_insert (by simp),ih,diff _ (by omega)]
      ring
  have exactSum := basic n rn
  have z : T (n+1)=0 := by
    unfold T
    rw [Nat.add_sub_cancel,Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [z,sub_zero] at exactSum
  let g := fun i => h i - ((n-i:ℕ):ℝ)*a
  have dec (i) (l : r ≤ i) (u : i < n) : g (i+1) ≤ g i := by
    unfold g
    rw [show n-i=n-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    linarith [step i l u]
  let S := fun j => ∑ k ∈ Finset.Icc r j, c k
  let V := fun j => ∑ k ∈ Finset.Icc r j, c k * g k
  have bound (j) (lo : r ≤ j) (hi : j ≤ n) : |V j-S j*g j| ≤ C*(g r-g j) := by
    induction j, lo using Nat.le_induction with
    | base => simp [V,S]
    | succ j lo ih =>
      have eq : Finset.Icc r (j+1) = insert (j+1) (Finset.Icc r j) := by ext k;simp;omega
      have l : V (j+1)-S (j+1)*g (j+1) = V j-S j*g j + S j*(g j-g (j+1)) := by
        unfold V S
        rw [eq,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
        ring
      rw [l]
      apply (abs_add_le _ _).trans
      have p := sub_nonneg.mpr (dec j lo hi)
      rw [abs_mul,abs_of_nonneg p]
      have v : |S j| ≤ C := prefixBd j (Finset.mem_Icc.mpr ⟨lo,by omega⟩)
      linarith [ih (by omega),mul_le_mul_of_nonneg_right v p]
  have l : |V n| ≤ C*g r := by
    have e : 0 ≤ g n := by simpa [g] using endh
    have b := abs_add_le (V n-S n*g n) (S n*g n)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg e] at b
    have u : |S n| ≤ C := prefixBd n (Finset.mem_Icc.mpr ⟨rn,le_rfl⟩)
    linarith [bound n rn le_rfl,mul_le_mul_of_nonneg_right u e]
  unfold V g at l
  simp only [mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul,exactSum] at l
  rw [mul_sub C,← mul_assoc C]
  exact l
