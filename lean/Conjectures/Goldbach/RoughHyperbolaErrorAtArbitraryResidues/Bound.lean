import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Dilate
import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Split
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem swap (X Y D : Finset ℕ) (F : ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ d ∈ D, F x y d) = ∑ d ∈ D, ∑ x ∈ X, ∑ y ∈ Y, F x y d := by
  rw [sum_comm (s:=D) (t:=X)]
  exact sum_congr rfl fun x _ => sum_comm

theorem reorder (X Y D : Finset ℕ) (E : ℕ → Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ x ∈ X, ∑ y ∈ Y, ∑ d ∈ D, ∑ e ∈ E d, F x y d e) =
    ∑ d ∈ D, ∑ e ∈ E d, ∑ x ∈ X, ∑ y ∈ Y, F x y d e := by
  rw [swap X Y D (fun x y d => ∑ e ∈ E d, F x y d e)]
  exact sum_congr rfl fun d _ => swap X Y (E d) (fun x y e => F x y d e)

theorem rectBound {ε C : ℝ} (hc : 0 < C) (est : Estimate ε C)
    (g Q c : ℕ) (hg : 0 < g) (hq : 0 < Q) (co : c.Coprime Q)
    (L H M B : ℕ) :
    |∑ x ∈ Ioc L H, ∑ y ∈ Ioc M B, big g Q c (x*y)| ≤
      4*C*(g.divisors.card:ℝ)^2*(Q:ℝ)^((1/2:ℝ)+ε) := by
  let D := 4*C*(Q:ℝ)^((1/2:ℝ)+ε)
  have pd : 0 ≤ D := by unfold D;positivity
  simp_rw [collapse g Q c _ hg,decompose g _ _ hg]
  rw [reorder (Ioc L H) (Ioc M B) g.divisors (fun d => (g/d).divisors)
    (fun x y d e => if d*e ∣ x ∧ g/d ∣ y then
      (ArithmeticFunction.moebius e:ℝ)*w Q c (x*y/g) else 0)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (b:=(∑ _d ∈ g.divisors, (g.divisors.card:ℝ) * D))
  · apply sum_le_sum
    intro d hd
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum (fun e he => cell hc est g Q c hg hq co L H M B d e hd he))
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ pd
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hg.ne'
      (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1))
  rw [sum_const,nsmul_eq_mul]
  unfold D
  exact le_of_eq (by ring)

end
end Rhe
