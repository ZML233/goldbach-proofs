import Conjectures.Kourovka.LaurentElementaryGeneration.Common

noncomputable section
namespace LaurentSteps.Farey

theorem small_shear {j : ℕ} (hj : 1 < j) {a : ℤ} (ha : a ≠ 0) (c : ℤ) :
    ∃ (i : ℕ) (q : ℤ), 0 < i ∧ i < j ∧ |(i : ℤ) * c + (j : ℤ) * q * a| ≤ |a| := by
  obtain ⟨m, k, hk, hkj, hb⟩ :=
    Real.exists_int_int_abs_mul_sub_le ((c : ℝ) / ((j : ℝ) * a))
      (show 0 < j - 1 by omega)
  have haj : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have he : ((j - 1 : ℕ) : ℝ) + 1 = j := by
    rw [Nat.cast_sub (by omega : 1 ≤ j)]
    ring
  rw [he] at hb
  have ht := mul_le_mul_of_nonneg_right hb (abs_nonneg ((j : ℝ) * a))
  rw [← abs_mul, show ((k : ℝ) * (c / ((j : ℝ) * a)) - m) * (j * a) =
    (k : ℝ) * c + j * (-m) * a by field_simp; ring] at ht
  rw [abs_mul (j : ℝ), abs_of_pos hjr, ← mul_assoc, one_div,
    inv_mul_cancel₀ hjr.ne', one_mul] at ht
  refine ⟨k.toNat, -m, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hk.le]
  exact_mod_cast ht

theorem mod_reduce {b : ℤ} (hb : b ≠ 0) (a : ℤ) :
    ∃ q : ℤ, (a + q * b).natAbs < b.natAbs := by
  refine ⟨-(a / b), ?_⟩
  rw [neg_mul, ← sub_eq_add_neg, mul_comm, ← Int.emod_def]
  have h₁ := Int.emod_nonneg a hb
  have h₂ := Int.emod_lt a hb
  omega

theorem minor_rep {a b : ℤ} (ha : 1 < a) (hab : IsCoprime a b) (p : ℤ) :
    ∃ c d : ℤ, 0 ≤ c ∧ c < a ∧ a * d - b * c = p := by
  obtain ⟨u,v,h⟩ := hab
  let k := (-v * p) / a
  refine ⟨(-v * p) % a, u*p - b*k, Int.emod_nonneg _ (by omega), ?_, ?_⟩
  · have := Int.emod_lt (-v*p) (show a ≠ 0 by omega)
    omega
  · rw [Int.emod_def]
    dsimp [k]
    linear_combination p * h

theorem minor_one {a b : ℤ} (ha : 1 < a) (hab : IsCoprime a b) :
    ∃ c d : ℤ, 0 < c ∧ c < a ∧ a * d - b * c = 1 := by
  obtain ⟨c,d,hc,hca,h⟩ := minor_rep ha hab 1
  refine ⟨c, d, ?_, hca, h⟩
  by_contra! h'
  have : c = 0 := by omega
  rw [this, mul_zero, sub_zero] at h
  have hu : IsUnit a := isUnit_iff_dvd_one.mpr ⟨d,h.symm⟩
  rcases Int.isUnit_iff.mp hu with h₁|h₁ <;> omega

theorem minor_alternative {a b c d : ℤ} {p : ℕ} (hp : p.Prime)
    (h : a * d - b * c = p) :
    IsCoprime c d ∨ ((p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) := by
  have gd : Int.gcd c d ∣ p := by
    apply Int.gcd_dvd_iff.mpr
    refine ⟨-b,a,?_⟩
    rw [← h]
    ring
  rcases hp.eq_one_or_self_of_dvd _ gd with h₁ | h₁
  · exact Or.inl (Int.isCoprime_iff_gcd_eq_one.mpr h₁)
  · subst p
    exact Or.inr ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩

theorem prime_minor {a b : ℤ} (ha : 1 < a) (hab : IsCoprime a b)
    {p : ℕ} (hp : p.Prime) :
    ∃ c d : ℤ, c.natAbs < a.natAbs ∧ IsCoprime c d ∧ a * d - b * c = p := by
  obtain ⟨c,d,hc,hca,h⟩ := minor_rep ha hab p
  by_cases hc0 : c = 0
  · subst c
    rw [mul_zero, sub_zero] at h
    have hd : a.natAbs ∣ p := ⟨d.natAbs, by
      simpa [Int.natAbs_mul] using (congrArg Int.natAbs h).symm⟩
    have hap := (hp.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)
    exact ⟨0,1,by omega, ⟨0,1,by norm_num⟩, by simp; omega⟩
  rcases minor_alternative hp h with hprim | ⟨hpc,hpd⟩
  · exact ⟨c,d,by omega,hprim,h⟩
  have h₂ : a * (d - b) - b * (c - a) = p := by linear_combination h
  rcases minor_alternative hp h₂ with hprim | ⟨hpc',hpd'⟩
  · exact ⟨c-a,d-b,by omega,hprim,h₂⟩
  have hpa : (p : ℤ) ∣ a := by simpa using dvd_sub hpc hpc'
  have hpb : (p : ℤ) ∣ b := by simpa using dvd_sub hpd hpd'
  have hu : IsUnit (p : ℤ) := hab.isUnit_of_dvd' hpa hpb
  have := hp.two_le
  rcases Int.isUnit_iff.mp hu with hh|hh <;> omega

end LaurentSteps.Farey
