import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Core
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem vpos (L H : ℕ) (f : ℕ → ℝ) : 0 ≤ v L H f := by
  exact add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)

theorem abel (L H : ℕ) (f F : ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (hb : ∀ t ∈ Ioc L H, |∑ x ∈ Ioc L t, F x| ≤ D) :
    |∑ x ∈ Ioc L H, f x * F x| ≤ D * v L H f := by
  by_cases hl : H ≤ L
  · rw [Ioc_eq_empty_of_le hl,sum_empty,abs_zero]
    exact mul_nonneg hd (vpos _ _ _)
  let d := fun i : ℕ => f (i+1) - f i
  have part (x : ℕ) (hx : x ∈ Ioc L H) :
      f x * F x = f H * F x -
        ∑ i ∈ Ico (L+1) H, (if x ≤ i then d i * F x else 0) := by
    obtain ⟨lx,xh⟩ := mem_Ioc.mp hx
    rw [← sum_filter,show {i ∈ Ico (L+1) H | x ≤ i} = Ico x H by ext; simp;omega,
        ← sum_mul,show (∑ i ∈ Ico x H, d i) = f H - f x from sum_Ico_sub f xh]
    ring
  rw [sum_congr rfl part,sum_sub_distrib,← mul_sum,sum_comm (s:=Ioc L H) (t:=Ico (L+1) H)]
  apply le_trans (abs_sub _ _)
  unfold v
  rw [mul_add,mul_sum _ _ D]
  apply add_le_add
  · rw [abs_mul,mul_comm D]
    exact mul_le_mul_of_nonneg_left (hb H (mem_Ioc.mpr ⟨by omega,le_rfl⟩)) (abs_nonneg _)
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  obtain ⟨a,b⟩ := mem_Ico.mp hi
  rw [← sum_filter,show {x ∈ Ioc L H | x ≤ i} = Ioc L i by ext; simp;omega,
    ← mul_sum,abs_mul,mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb i (mem_Ioc.mpr ⟨by omega,by omega⟩)) (abs_nonneg _)

theorem twice (L H M B : ℕ) (f h : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
    (hb : ∀ t r, |∑ x ∈ Ioc L t, ∑ y ∈ Ioc M r, F x y| ≤ D) :
    |∑ x ∈ Ioc L H, ∑ y ∈ Ioc M B, f x * h y * F x y| ≤ D * v L H f * v M B h := by
  rw [sum_comm]
  have fact (x y : ℕ) : f x * h y * F x y = h y * (f x * F x y) := by ring
  simp_rw [fact,← mul_sum]
  apply abel M B h (fun y => ∑ x ∈ Ioc L H, f x * F x y) _ (mul_nonneg hd (vpos _ _ _))
  intro r _
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact abel L H f (fun x => ∑ y ∈ Ioc M r, F x y) D hd (fun t _ => hb t r)

end
end Rhe
