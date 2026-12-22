import Conjectures.Goldbach.RoughVaughanCoefficientsOnMultiples.Defs

noncomputable section
open Finset
open scoped Classical
namespace Vmult

private theorem harm_mult {Z g : ℕ} (hg : 0 < g) :
    (∑ b ∈ (Icc 1 Z).filter (fun b => g ∣ b), (g:ℝ)/(b:ℝ)) ≤ 1+Real.log Z := by
  calc
    _ ≤ ∑ k ∈ Icc 1 Z, (k:ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_injOn (fun b : ℕ => b/g)
      · intro b hb c hc he
        have hb' := (mem_filter.mp hb).2
        have hc' := (mem_filter.mp hc).2
        have h₁ := Nat.div_mul_cancel hb'
        have h₂ := Nat.div_mul_cancel hc'
        change b/g = c/g at he
        rw [he] at h₁
        exact h₁.symm.trans h₂
      · intro k hk
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
        have hb' := mem_filter.mp hb
        refine mem_Icc.mpr ⟨?_, (Nat.div_le_self _ _).trans (mem_Icc.mp hb'.1).2⟩
        exact Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hb'.1).1) hb'.2) hg
      · intro b hb
        have hb' := mem_filter.mp hb
        have he : (b/g)*g=b := Nat.div_mul_cancel hb'.2
        have hreal : ((b/g:ℕ):ℝ)*(g:ℝ)=(b:ℝ) := by exact_mod_cast he
        have hb0 : (b:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hb'.1).1))
        have hg0 : (g:ℝ) ≠ 0 := by positivity
        rw [← hreal]
        rw [div_mul_eq_div_div]
        field_simp
        exact le_rfl
      · intro k hk _
        positivity
    _ ≤ _ := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log Z

private theorem gcd_harm {Z t : ℕ} (ht : 0 < t) :
    (∑ b ∈ Icc 1 Z, (t.gcd b:ℝ)/(b:ℝ)) ≤ τ t*(1+Real.log Z) := by
  calc
    _ ≤ ∑ b ∈ Icc 1 Z, ∑ g ∈ t.divisors, if g ∣ b then (g:ℝ)/(b:ℝ) else 0 := by
      apply sum_le_sum
      intro b hb
      have hg : t.gcd b ∈ t.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, ht.ne'⟩
      exact (by
        simpa only [ite_eq_left (Nat.gcd_dvd_right t b)] using
          (single_le_sum (f := fun g : ℕ => if g ∣ b then (g:ℝ)/(b:ℝ) else 0)
            (fun i _ => by split_ifs <;> positivity) hg))
    _ = ∑ g ∈ t.divisors, ∑ b ∈ (Icc 1 Z).filter (fun b => g ∣ b), (g:ℝ)/(b:ℝ) := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ _g ∈ t.divisors, (1+Real.log Z) := by
      apply sum_le_sum
      intro g hg
      exact harm_mult (Nat.pos_of_mem_divisors hg)
    _ = _ := by simp [τ, nsmul_eq_mul]; ring

private theorem row_bound {C:ℝ} (hc:1 ≤ C)
    (hm:∀ Z t:ℕ, 1 ≤ t → t ≤ Z → |mult Z t| ≤ C*(τ t)^2/(t:ℝ)*wt Z t)
    {Z t b:ℕ} (ht:1 ≤ t) (htZ:t ≤ Z) :
    |∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a*b), M a|
      ≤ C*(τ t)^2/(t:ℝ)*wt Z t*(t.gcd b:ℝ) := by
  let s := t / t.gcd b
  have hg : 0 < t.gcd b := Nat.gcd_pos_of_pos_left b (by omega)
  have hgd := Nat.gcd_dvd_left t b
  have hs : 1 ≤ s := Nat.div_pos (Nat.gcd_le_left b (by omega)) hg
  have hst : s ≤ t := Nat.div_le_self _ _
  have hsd : s ∣ t := ⟨t.gcd b, (Nat.div_mul_cancel hgd).symm⟩
  have hset : (Icc 1 Z).filter (fun a => t ∣ a*b) =
      (Icc 1 Z).filter (fun a => s ∣ a) := by
    ext a
    simp only [mem_filter, and_congr_right_iff]
    intro _
    change t ∣ a*b ↔ t / t.gcd b ∣ a
    rw [Nat.div_dvd_iff_dvd_mul hgd hg, Nat.mul_comm (t.gcd b) a, Nat.dvd_mul_gcd_iff_dvd_mul]
  rw [hset]
  change |mult Z s| ≤ _
  have hτ : τ s ≤ τ t := by
    unfold τ
    exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (show t ≠ 0 by omega) hsd)
  have hw : wt Z s ≤ wt Z t := by
    unfold wt
    apply Real.rpow_le_rpow
    · positivity
    · gcongr
    · norm_num [α]
  have he : (s:ℝ)*(t.gcd b:ℝ)=(t:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hgd
  have hs0 : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have ht0 : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  calc
    _ ≤ C*(τ s)^2/(s:ℝ)*wt Z s := hm Z s hs (hst.trans htZ)
    _ ≤ C*(τ t)^2/(s:ℝ)*wt Z t := by
      have hC : 0 ≤ C := by linarith
      have hτs : 0 ≤ τ s := by unfold τ; positivity
      have hτt : 0 ≤ τ t := by unfold τ; positivity
      have hws : 0 ≤ wt Z s := by unfold wt; positivity
      gcongr
    _ = _ := by
      field_simp
      rw [← he]
      ring

theorem term_bound {C:ℝ} (hc:1 ≤ C)
    (hm:∀ Z t:ℕ, 1 ≤ t → t ≤ Z → |mult Z t| ≤ C*(τ t)^2/(t:ℝ)*wt Z t)
    {Z t:ℕ} (ht:1 ≤ t) (htZ:t ≤ Z) :
    |term Z t| ≤ C*(1+Real.log Z)^2*(τ t)^3/(t:ℝ)*wt Z t := by
  have hC : 0 ≤ C := by linarith
  have hlog : 0 ≤ Real.log Z := Real.log_natCast_nonneg Z
  let K := C*(τ t)^2/(t:ℝ)*wt Z t
  have hK : 0 ≤ K := by dsimp [K, τ, wt]; positivity
  calc
    |term Z t| ≤ ∑ b ∈ Icc 1 Z, |(ArithmeticFunction.vonMangoldt b:ℝ)/(b:ℝ) *
        (∑ a ∈ (Icc 1 Z).filter (fun a => t ∣ a*b), M a)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ Icc 1 Z, (Real.log Z)*K*((t.gcd b:ℝ)/(b:ℝ)) := by
      apply sum_le_sum
      intro b hb
      have hΛ : ArithmeticFunction.vonMangoldt b ≤ Real.log Z :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (show 0 < b by exact lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp hb).1))
            (by exact_mod_cast (mem_Icc.mp hb).2))
      rw [abs_mul, abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
      calc
        _ ≤ (Real.log Z/(b:ℝ))*(K*(t.gcd b:ℝ)) := by
          apply mul_le_mul
          · exact div_le_div_of_nonneg_right hΛ (by positivity)
          · exact row_bound hc hm ht htZ
          · positivity
          · positivity
        _ = _ := by ring
    _ = Real.log Z*K*(∑ b ∈ Icc 1 Z, (t.gcd b:ℝ)/(b:ℝ)) := by rw [mul_sum]
    _ ≤ Real.log Z*K*(τ t*(1+Real.log Z)) :=
      mul_le_mul_of_nonneg_left (gcd_harm (by omega)) (mul_nonneg hlog hK)
    _ ≤ (1+Real.log Z)*K*(τ t*(1+Real.log Z)) := by
      gcongr
      · unfold τ; positivity
      · linarith
    _ = _ := by dsimp [K]; ring

end Vmult
