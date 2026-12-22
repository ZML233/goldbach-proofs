import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ModEq
import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
open Finset
open scoped Classical
namespace Ral
noncomputable section

def total (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (X : ℕ) := ∑ i ∈ (Icc 1 X).filter P, f i
def num (P : ℕ → Prop) [DecidablePred P] (X : ℕ) : ℝ := ((Icc 1 X).filter P).card
def variation (X : ℕ) (f : ℕ → ℝ) := |f X| + ∑ i ∈ Ico 1 X, |f (i+1)-f i|

lemma abel (P : ℕ → Prop) [DecidablePred P] (X : ℕ) (f : ℕ → ℝ) :
    total P f X = num P X * f X - ∑ n ∈ Ico 1 X, num P n * (f (n+1)-f n) := by
  let A := (Icc 1 X).filter P
  have each (x : ℕ) (hx : x ∈ A) :
      f x = f X - ∑ n ∈ Ico 1 X, if x ≤ n then f (n+1)-f n else 0 := by
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hx).1
    rw [← sum_filter,show (Ico 1 X).filter (fun n => x ≤ n) = Ico x X by
      ext k; simp only [mem_filter,mem_Ico]; omega,sum_Ico_sub f u]
    ring
  unfold total
  rw [sum_congr (s₁:=A) rfl each,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i hi
  have li := mem_Ico.mp hi
  rw [← sum_filter,show A.filter (fun x => x ≤ i) = (Icc 1 i).filter P by
    ext x; simp only [A,mem_filter,mem_Icc]; grind,sum_const,nsmul_eq_mul]
  rfl

lemma partial_est (P : ℕ → Prop) [DecidablePred P] (X : ℕ) (f : ℕ → ℝ) (a : ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → |num P n - a*n| ≤ 1) :
    |total P f X - a * ∑ n ∈ Icc 1 X, f n| ≤ variation X f := by
  by_cases hx : X = 0
  · subst X; simp [total,variation]
  have allx (x : ℕ) : num (fun _ => True) x = (x:ℝ) := by
    simp [num,Nat.card_Icc]
  have e := abel (fun _ => True) X f
  simp only [allx,total,filter_true] at e
  rw [abel,e,mul_sub,mul_sum,sub_sub_sub_comm,← sum_sub_distrib,← mul_assoc,← sub_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right (h X (by omega)) (abs_nonneg (f X))
  · apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro n hn
    rw [← mul_assoc a,← sub_mul,abs_mul]
    simpa using mul_le_mul_of_nonneg_right (h n (mem_Ico.mp hn).1)
      (abs_nonneg (f (n+1)-f n))

lemma switchSum (M X : ℕ) (hm : 1 ≤ M) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) :
    (∑ u ∈ (Icc 1 (X/M)).filter (fun u => P (M*u)), f (M*u)) =
      total (fun x => M ∣ x ∧ P x) f X := by
  apply sum_bij (fun u _ => M*u)
  · intro u h
    obtain ⟨h,hu⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hm l,by rw [mul_comm];exact (Nat.le_div_iff_mul_le hm).mp r⟩,
      Nat.dvd_mul_right _ _,hu⟩
  · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm he
  · intro x hx
    obtain ⟨hx,hd,hp⟩ := mem_filter.mp hx
    obtain ⟨u,rfl⟩ := hd
    obtain ⟨l,r⟩ := mem_Icc.mp hx
    exact ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left l,
      (Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])⟩,hp⟩,rfl⟩
  · exact fun _ _ => rfl

end
end Ral
