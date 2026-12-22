import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Exc

noncomputable section
open Finset
open scoped Classical
namespace Vmult

def R (Z t : ℕ) (f : ℝ → ℝ) :=
  ∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a), M a * f (Real.log Z - Real.log a)

private lemma factor (Z t : ℕ) (ht : 1 ≤ t) (hz : t ≤ Z) (f : ℝ → ℝ) :
    R Z t f = M t * F f t ((Z:ℝ)/t) := by
  have hp : 0 < t := ht
  have hpr : (0:ℝ) < t := by exact_mod_cast hp
  have hzr : (0:ℝ) < Z := by exact_mod_cast hp.trans_le hz
  have mem (m : ℕ) : t*m ∈ Icc 1 Z ↔ m ∈ Icc 1 ⌊(Z:ℝ)/t⌋₊ := by
    simp only [mem_Icc, Nat.le_floor_iff (div_pos hzr hpr).le, le_div_iff₀ hpr,
      mul_comm (m:ℝ), ← Nat.cast_mul, Nat.cast_le]
    exact and_congr (Nat.mul_pos_iff_of_pos_left hp) Iff.rfl
  unfold R F
  rw [sum_filter (s := Icc 1 ⌊(Z:ℝ)/t⌋₊), mul_sum]
  symm
  refine sum_bij (fun m _ => t*m) ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨(mem m).mpr hm, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hn', m, rfl⟩ := mem_filter.mp hn
    exact ⟨m, (mem m).mp hn', rfl⟩
  · intro m hm
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
    by_cases h : m.Coprime t
    · rw [ite_eq_left h]
      unfold M
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h.symm,
        Nat.cast_mul, Real.log_mul hpr.ne' hm'.ne', Real.log_div hzr.ne' hpr.ne',
        sub_add_eq_sub_sub, Int.cast_mul, ← div_mul_div_comm, mul_assoc]
    · have hn : ¬Squarefree (t*m) := fun hs => h (Nat.squarefree_mul_iff.mp hs).1.symm
      simp [h, M, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]

theorem extract (f:ℝ→ℝ) (L C:ℝ) (hc:1 ≤ C) (hL:|L|≤1)
    (base:∀ x:ℝ, 1 ≤ x → |F f 1 x - L| ≤ C*x^(-α))
    (Z t : ℕ) (ht : 1 ≤ t) (hz : t ≤ Z) :
    |R Z t f - L * ((ArithmeticFunction.moebius t : ℝ) / (t.totient:ℝ))| ≤
       C*(τ t)^2/(t:ℝ)*wt Z t := by
  rw [factor Z t ht hz]
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
  have hz' : (t:ℝ) ≤ Z := by exact_mod_cast hz
  have hc' : 0 < C := by linarith
  by_cases hs : Squarefree t
  · have he := lift_bound f L C hc hL base t ht hs ((Z:ℝ)/t) ((one_le_div ht').mpr hz')
    have ha : |M t| = 1/(t:ℝ) := by
      rw [M, abs_div, abs_of_pos ht', ← Int.cast_abs,
        ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs, Int.cast_one]
    have hb : L * ((ArithmeticFunction.moebius t : ℝ) / (t.totient:ℝ)) =
        M t * (L * ((t:ℝ)/(t.totient:ℝ))) := by
      unfold M
      have : (0:ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < t from ht)
      field_simp
    rw [hb, ← mul_sub, abs_mul, ha]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1/(t:ℝ))).trans_eq ?_
    rw [wt, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    ring
  · rw [M, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp only [Int.cast_zero, zero_div, zero_mul, mul_zero, sub_zero, abs_zero]
    unfold wt
    positivity

end Vmult
