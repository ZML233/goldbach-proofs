import Conjectures.Goldbach.RoughHyperbolaErrorAtArbitraryResidues.Core
open Finset
open scoped Classical
namespace Rhe
noncomputable section

def big (g Q c a : ℕ) : ℝ :=
  (if a % (g * Q) = (g * c) % (g * Q) then 1 else 0) -
    (if a.gcd (g * Q) = g then 1 else 0) / (Q.totient:ℝ)

theorem collapse (g Q c a : ℕ) (hg : 0 < g) :
    big g Q c a = if g ∣ a then w Q c (a/g) else 0 := by
  by_cases ha : g ∣ a
  · rw [ite_eq_left ha]
    obtain ⟨b,rfl⟩ := ha
    have me : (g*b) % (g*Q) = (g*c) % (g*Q) ↔ b % Q = c % Q :=
      Nat.ModEq.mul_left_cancel_iff' hg.ne'
    have ce : (g*b).gcd (g*Q) = g ↔ b.Coprime Q := by
      rw [Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one]
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hg (by rw [h,mul_one]),fun h => by rw [h,mul_one]⟩
    simp only [big,w,Nat.mul_div_cancel_left _ hg,me,ce]
  have ne : a % (g * Q) ≠ (g * c) % (g * Q) := fun h =>
    ha (((show a ≡ g*c [MOD g*Q] from h).dvd_iff (dvd_mul_right g Q)).mpr (dvd_mul_right g c))
  have ne' : a.gcd (g*Q) ≠ g := fun h => ha (h ▸ Nat.gcd_dvd_left a (g*Q))
  simp [big,ne,ne',ha]

theorem muSum (n : ℕ) :
    (∑ e ∈ n.divisors, (ArithmeticFunction.moebius e:ℝ)) = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem select (x g d : ℕ) (hg : 0 < g) (hd : d ∣ g) (t : ℝ) :
    (∑ e ∈ (g/d).divisors, if d*e ∣ x then (ArithmeticFunction.moebius e:ℝ)*t else 0) =
    if x.gcd g = d then t else 0 := by
  by_cases hx : d ∣ x
  · have dp := Nat.pos_of_dvd_of_pos hd hg
    have dd := Nat.div_pos (Nat.le_of_dvd hg hd) dp
    have hdiv : ((g/d).divisors.filter (fun e => d*e ∣ x)) = ((x/d).gcd (g/d)).divisors := by
      ext e
      simp only [mem_filter,Nat.mem_divisors,
        Nat.dvd_gcd_iff,Nat.dvd_div_iff_mul_dvd hx]
      exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,(Nat.gcd_pos_of_pos_right (x/d) dd).ne'⟩,
        fun h => ⟨⟨h.1.2,dd.ne'⟩,h.1.1⟩⟩
    have hgcd : (x/d).gcd (g/d) = 1 ↔ x.gcd g = d := by
      have k : d * (x/d).gcd (g/d) = x.gcd g := by
        rw [← Nat.gcd_mul_left,Nat.mul_div_cancel' hx,Nat.mul_div_cancel' hd]
      rw [← k]
      exact ⟨fun h => by rw [h,mul_one],fun h => Nat.eq_of_mul_eq_mul_left dp (by rw [h,mul_one])⟩
    rw [← sum_filter,hdiv,← sum_mul,muSum,if_congr hgcd rfl rfl]
    split <;> simp
  have ne : x.gcd g ≠ d := fun h => hx (h ▸ Nat.gcd_dvd_left x g)
  rw [ite_eq_right ne]
  exact sum_eq_zero fun e _ => ite_eq_right fun h => hx (dvd_trans (dvd_mul_right d e) h)

theorem decompose (g x y : ℕ) (hg : 0 < g) (t : ℝ) :
    (if g ∣ x*y then t else 0) =
    ∑ d ∈ g.divisors, ∑ e ∈ (g/d).divisors,
      if d*e ∣ x ∧ g/d ∣ y then (ArithmeticFunction.moebius e:ℝ)*t else 0 := by
  have h (d : ℕ) (hd : d ∈ g.divisors) :
      (∑ e ∈ (g/d).divisors, if d*e ∣ x ∧ g/d ∣ y then (ArithmeticFunction.moebius e:ℝ)*t else 0)
       = if g/d ∣ y then (if x.gcd g = d then t else 0) else 0 := by
    by_cases hy : g/d ∣ y
    · simp only [hy,and_true,ite_true,select x g d hg (Nat.mem_divisors.mp hd).1]
    simp [hy]
  have dx := Nat.gcd_dvd_left x g
  have dg := Nat.gcd_dvd_right x g
  have dp := Nat.gcd_pos_of_pos_right x hg
  have iff : g / x.gcd g ∣ y ↔ g ∣ x*y := by
    have cop := Nat.coprime_div_gcd_div_gcd dp
    rw [← cop.symm.dvd_mul_left,← Nat.mul_dvd_mul_iff_left dp,← mul_assoc,
      Nat.mul_div_cancel' dg,Nat.mul_div_cancel' dx]
  rw [sum_congr rfl h,sum_eq_single_of_mem (x.gcd g) (Nat.mem_divisors.mpr ⟨dg,hg.ne'⟩)]
  · simp only [iff,ite_true]
  intro d _ ne
  simp [Ne.symm ne]

end
end Rhe
