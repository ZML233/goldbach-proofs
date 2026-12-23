import Conjectures.TriangleLogSaving.Fb13.FBRam

noncomputable section
namespace FB
open Finset Filter
open scoped Classical

private theorem fg_distinct {q a s b : ℕ} (ha : a < q) (hb : b < s)
    (hca : a.Coprime q) (hcb : b.Coprime s)
    (hne : (⟨q,a⟩ : Frac) ≠ ⟨s,b⟩) :
    (a:ℝ)/q ≠ (b:ℝ)/s := by
  intro he
  have hq : 0 < q := by omega
  have hs : 0 < s := by omega
  have hm : a*s = b*q := by
    exact_mod_cast (div_eq_div_iff (by positivity : (q:ℝ) ≠ 0)
      (by positivity : (s:ℝ) ≠ 0)).mp he
  have hqs : q ∣ s := hca.symm.dvd_of_dvd_mul_left (by rw [hm]; exact dvd_mul_left _ _)
  have hsq : s ∣ q := hcb.symm.dvd_of_dvd_mul_left (by rw [← hm]; exact dvd_mul_left _ _)
  have e := Nat.dvd_antisymm hqs hsq
  subst s
  have e' := Nat.eq_of_mul_eq_mul_right hq hm
  subst b
  exact hne rfl

private theorem fg_ne_int {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hy' : y < 1) (hne : x ≠ y) (z : ℤ) :
    x - y - z ≠ 0 := by
  intro h
  by_cases hz : z = 0
  · subst z
    rw [Int.cast_zero, sub_zero] at h
    exact hne (sub_eq_zero.mp h)
  have h₁ : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h₂ : |(z:ℝ)| < 1 := abs_lt.mpr ⟨by linarith only [h,hx,hy'],by linarith only [h,hy,hx']⟩
  exact h₂.not_ge h₁

private theorem fg_den {q a s b : ℕ} (ha : a < q) (hb : b < s)
    (hne : (a:ℝ)/q ≠ (b:ℝ)/s) (z : ℤ) :
    1 ≤ (q:ℝ)*s * |(a:ℝ)/q - (b:ℝ)/s - z| := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hne' := fg_ne_int (by positivity : 0 ≤ (a:ℝ)/q)
    ((div_lt_one hq).mpr (by exact_mod_cast ha)) (by positivity : 0 ≤ (b:ℝ)/s)
    ((div_lt_one hs).mpr (by exact_mod_cast hb)) hne z
  let D : ℤ := (a:ℤ)*s - (b:ℤ)*q - z*(q:ℤ)*s
  have hd : (q:ℝ)*s * ((a:ℝ)/q - (b:ℝ)/s - z) = (D:ℝ) := by
    unfold D
    push_cast
    field_simp
  have hd' : D ≠ 0 := by
    have hn := mul_ne_zero (mul_pos hq hs).ne' hne'
    rw [hd] at hn
    exact_mod_cast hn
  calc
    1 ≤ |(D:ℝ)| := by exact_mod_cast Int.one_le_abs hd'
    _ = _ := by rw [← hd, abs_mul, abs_of_pos (mul_pos hq hs)]

theorem gap : GapBound := by
  rintro h ⟨q,a⟩ hp ⟨s,b⟩ hr hne z
  simp only [packet, mem_sigma, mem_Icc, units, mem_filter, mem_range] at hp hr
  have hd := fg_distinct hp.2.1 hr.2.1 hp.2.2 hr.2.2 hne
  refine (fg_den hp.2.1 hr.2.1 hd z).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  rw [sq]
  exact_mod_cast Nat.mul_le_mul hp.1.2 hr.1.2

private def fg_unit (u : ℝ) := Complex.exp (Complex.I * ↑(2 * Real.pi * u))

private theorem fg_unit_norm (u : ℝ) : ‖fg_unit u‖ = 1 := by
  rw [fg_unit, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem fg_phase (u : ℝ) (j : ℕ) : PF.phase u j = fg_unit u ^ j := by
  rw [PF.phase, fg_unit, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem fg_chord (u : ℝ) : 4 * |u - round u| ≤ ‖fg_unit u - 1‖ := by
  have hπ := Real.pi_pos
  have ht : |Real.pi * (u - round u)| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (abs_sub_round u) hπ.le
  have hs := Real.mul_abs_le_abs_sin ht
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at hs
  rw [show Real.pi * (u - round u) = Real.pi * u - round u * Real.pi by ring,
    Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at hs
  rw [fg_unit, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2), show 2 * Real.pi * u / 2 = Real.pi * u by ring]
  linarith only [hs]

theorem geometric : Geometric := by
  intro u B hB hdist a b
  by_cases hab : a < b
  · have hi : Ioc a b = Ico (a+1) (b+1) := by
      ext i
      simp only [mem_Ioc, mem_Ico]
      omega
    have ht : 2 ≤ B * ‖fg_unit u - 1‖ := by
      linarith only [hdist (round u), mul_le_mul_of_nonneg_left (fg_chord u) hB.le]
    have hpos : 0 < ‖fg_unit u - 1‖ := by
      by_contra! h
      linarith only [ht, mul_nonpos_of_nonneg_of_nonpos hB.le h]
    simp only [hi, fg_phase]
    refine le_of_mul_le_mul_right (le_trans ?_ ht) hpos
    rw [← norm_mul, geom_sum_Ico_mul _ (Nat.succ_le_succ hab.le)]
    exact (norm_sub_le _ _).trans (by simp only [norm_pow, fg_unit_norm, one_pow]; norm_num)
  · rw [Ioc_eq_empty hab, sum_empty, norm_zero]
    exact hB.le

end FB
end
