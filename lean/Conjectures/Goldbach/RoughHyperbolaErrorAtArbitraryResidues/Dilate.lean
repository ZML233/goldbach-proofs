import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Long
open Finset
open scoped Classical
namespace Rhe
noncomputable section

theorem multiples (p L H : ℕ) (hp : 0 < p) (F : ℕ → ℝ) :
    (∑ x ∈ Ioc L H, if p ∣ x then F x else 0) =
    ∑ x ∈ Ioc (L/p) (H/p), F (p*x) := by
  rw [← sum_filter]
  symm
  have iff (x : ℕ) : x ∈ Ioc (L/p) (H/p) ↔ p*x ∈ Ioc L H := by
    simp only [mem_Ioc,Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,mul_comm p x]
  apply sum_bij (fun x _ => p*x)
  · exact fun x hx => mem_filter.mpr ⟨(iff x).mp hx,dvd_mul_right p x⟩
  · exact fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro a ha
    obtain ⟨h,⟨x,rfl⟩⟩ := mem_filter.mp ha
    exact ⟨x,(iff x).mpr h,rfl⟩
  · exact fun _ _ => rfl

theorem plane (p q L H M B : ℕ) (hp : 0 < p) (hq : 0 < q) (F : ℕ → ℕ → ℝ) :
    (∑ x ∈ Ioc L H, ∑ y ∈ Ioc M B, if p ∣ x ∧ q ∣ y then F x y else 0) =
    ∑ x ∈ Ioc (L/p) (H/p), ∑ y ∈ Ioc (M/q) (B/q), F (p*x) (q*y) := by
  have eq (x : ℕ) :
      (∑ y ∈ Ioc M B, if p ∣ x ∧ q ∣ y then F x y else 0) =
      if p ∣ x then (∑ y ∈ Ioc (M/q) (B/q), F x (q*y)) else 0 := by
    by_cases hx : p ∣ x
    · simp only [hx,true_and,ite_true,multiples q M B hq (F x)]
    simp [hx]
  simp_rw [eq]
  exact multiples p L H hp (fun x => ∑ y ∈ Ioc (M/q) (B/q), F x (q*y))

theorem cell {ε C : ℝ} (hc : 0 < C) (est : Estimate ε C)
    (g Q c : ℕ) (hg : 0 < g) (hq : 0 < Q) (co : c.Coprime Q)
    (L H M B d e : ℕ) (hd : d ∈ g.divisors) (he : e ∈ (g/d).divisors) :
    |∑ x ∈ Ioc L H, ∑ y ∈ Ioc M B, if d*e ∣ x ∧ g/d ∣ y then
      (ArithmeticFunction.moebius e:ℝ)*w Q c (x*y/g) else 0| ≤ 4*C*(Q:ℝ)^((1/2:ℝ)+ε) := by
  have dp := Nat.pos_of_mem_divisors hd
  have ep := Nat.pos_of_mem_divisors he
  have dvg := (Nat.mem_divisors.mp hd).1
  have dd := Nat.div_pos (Nat.le_of_dvd hg dvg) dp
  have eq (x y : ℕ) : d*e*x*(g/d*y)/g = e*(x*y) := by
    calc
      _ = (d*(g/d))*(e*(x*y))/g := by congr 1;ring
      _ = _ := by rw [Nat.mul_div_cancel' dvg,Nat.mul_div_cancel_left _ hg]
  rw [plane (d*e) (g/d) L H M B (Nat.mul_pos dp ep) dd
    (fun x y => (ArithmeticFunction.moebius e:ℝ)*w Q c (x*y/g))]
  simp_rw [eq,← mul_sum]
  rw [abs_mul]
  have mu : |(ArithmeticFunction.moebius e:ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=e))
  exact (mul_le_of_le_one_left (abs_nonneg _) mu).trans (scaled hc est Q c hq co e _ _ _ _)

end
end Rhe
