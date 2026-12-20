import Mathlib

theorem Conjectures.Goldbach.ZparFejerKernelNonnegAndTail : (by
  classical
  exact (
(∀ (H : ℕ), 0 < H → ∀ (α : ℝ),
    let F : ℂ := ∑ k ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
      ((((H : ℝ) - (k.natAbs : ℝ)) / ((H : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ));
    F.im = 0 ∧ 0 ≤ F.re ∧ F.re ≤ 1 ∧
    (Real.sin (Real.pi * α) ≠ 0 →
      F.re = (Real.sin (Real.pi * (H : ℝ) * α) / ((H : ℝ) * Real.sin (Real.pi * α))) ^ 2) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → (∀ m : ℤ, δ ≤ |α - (m : ℝ)|) →
      F.re ≤ 1 / (4 * (H : ℝ) ^ 2 * δ ^ 2)))
)) := by
  intro H hH α F
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α : ℂ))
  let S : ℂ := ∑ j ∈ Finset.range H, z ^ j
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hH_ne : (H : ℝ) ≠ 0 := ne_of_gt hH_pos
  have hz_pow : ∀ n : ℕ, z ^ n = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (α : ℂ)) := by
    intro n
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hz_conj : ∀ n : ℕ, starRingEnd ℂ (z ^ n) =
      Complex.exp (2 * Real.pi * Complex.I * (-(n : ℤ) : ℂ) * (α : ℂ)) := by
    intro n
    rw [hz_pow n, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast, Int.cast_neg,
      Int.cast_natCast]
    ring
  have hz_mul_conj : ∀ a b : ℕ, z ^ a * starRingEnd ℂ (z ^ b) =
      Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ)) : ℂ) * (α : ℂ)) := by
    intro a b
    rw [hz_pow a, hz_conj b, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpair_count : ∀ k ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
      ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
        H - k.natAbs := by
    intro k hk
    rw [Finset.mem_Ioo] at hk
    by_cases hk0 : 0 ≤ k
    · have hk_eq : k = (k.natAbs : ℤ) := (Int.natAbs_of_nonneg hk0).symm
      have hk_lt : k.natAbs < H := by omega
      have hcard :
          ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
            (Finset.range (H - k.natAbs)).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          ext <;> omega
        · intro b hb
          rw [Finset.mem_range] at hb
          refine ⟨(b + k.natAbs, b), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
      rw [hcard, Finset.card_range]
    · have hk_neg : k = -(k.natAbs : ℤ) := by
        have h1 : k < 0 := lt_of_not_ge hk0
        rw [Int.ofNat_natAbs_of_nonpos (le_of_lt h1)]
        ring
      have hk_lt : k.natAbs < H := by omega
      have hcard :
          ((Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
            (Finset.range (H - k.natAbs)).card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          ext <;> omega
        · intro a ha
          rw [Finset.mem_range] at ha
          refine ⟨(a, a + k.natAbs), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
      rw [hcard, Finset.card_range]
  have hS_sq : S * starRingEnd ℂ S =
      ∑ k ∈ Finset.Ioo (-(H : ℤ)) (H : ℤ),
        (((H : ℝ) - (k.natAbs : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
    have hexp : S * starRingEnd ℂ S =
        ∑ p ∈ Finset.range H ×ˢ Finset.range H,
          Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * (α : ℂ)) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      exact hz_mul_conj p.1 p.2
    rw [hexp]
    symm
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ))
      (s := Finset.range H ×ˢ Finset.range H)
      (t := Finset.Ioo (-(H : ℤ)) (H : ℤ))]
    · apply Finset.sum_congr rfl
      intro k hk
      have hconst :
          ∑ p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
            Complex.exp (2 * Real.pi * Complex.I * (((p.1 : ℤ) - (p.2 : ℤ)) : ℂ) * (α : ℂ)) =
          ∑ _p ∈ (Finset.range H ×ˢ Finset.range H).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_filter] at hp
        have hk_cast : (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) = (k : ℂ) := by exact_mod_cast hp.2
        rw [← hk_cast]
        push_cast
        ring
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hpair_count k hk]
      have hk_le : k.natAbs ≤ H := by
        rw [Finset.mem_Ioo] at hk
        omega
      push_cast [Nat.cast_sub hk_le]
      ring
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_Ioo]
      omega
  have hF_eq : F = ((Complex.normSq S / (H : ℝ) ^ 2 : ℝ) : ℂ) := by
    have hmul : F = ((((H : ℝ) ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (S * starRingEnd ℂ S) := by
      dsimp only [F]
      rw [hS_sq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [hmul, Complex.mul_conj]
    push_cast
    ring
  have hF_im : F.im = 0 := by
    rw [hF_eq, Complex.ofReal_im]
  have hF_re : F.re = Complex.normSq S / (H : ℝ) ^ 2 := by
    rw [hF_eq, Complex.ofReal_re]
  have hF_nonneg : 0 ≤ F.re := by
    rw [hF_re]
    exact div_nonneg (Complex.normSq_nonneg S) (sq_nonneg (H : ℝ))
  have hnorm_S_le : ‖S‖ ≤ (H : ℝ) := by
    calc
      ‖S‖ ≤ ∑ j ∈ Finset.range H, ‖z ^ j‖ := norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range H, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hz_pow j]
        have harg : 2 * Real.pi * Complex.I * (j : ℂ) * (α : ℂ) =
            ((2 * Real.pi * (j : ℝ) * α : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      _ = (H : ℝ) := by simp
  have hF_le_one : F.re ≤ 1 := by
    rw [hF_re, Complex.normSq_eq_norm_sq]
    have hsq : ‖S‖ ^ 2 ≤ (H : ℝ) ^ 2 := by
      nlinarith [norm_nonneg S]
    exact (div_le_one (sq_pos_of_pos hH_pos)).mpr hsq
  have hnorm_exp_sub_one : ∀ t : ℝ,
      ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
    intro t
    have hfac : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
        Complex.exp ((Real.pi * t : ℝ) * Complex.I) *
          (Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
            Complex.exp (-(Real.pi * t : ℝ) * Complex.I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : ((Real.pi * t : ℝ) : ℂ) * Complex.I + ((Real.pi * t : ℝ) : ℂ) * Complex.I =
          2 * Real.pi * Complex.I * (t : ℂ) := by
        push_cast
        ring
      have h2 : ((Real.pi * t : ℝ) : ℂ) * Complex.I + -((Real.pi * t : ℝ) : ℂ) * Complex.I = 0 := by
        ring
      rw [h1, h2, Complex.exp_zero]
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hdiff : Complex.exp ((Real.pi * t : ℝ) * Complex.I) -
        Complex.exp (-(Real.pi * t : ℝ) * Complex.I) =
        ((2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hclosed : Real.sin (Real.pi * α) ≠ 0 →
      F.re = (Real.sin (Real.pi * (H : ℝ) * α) / ((H : ℝ) * Real.sin (Real.pi * α))) ^ 2 := by
    intro hsin
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      apply hsin
      have h := hnorm_exp_sub_one α
      change ‖z - 1‖ = _ at h
      rw [hz1, sub_self, norm_zero] at h
      linarith [abs_eq_zero.mp (by linarith : |Real.sin (Real.pi * α)| = 0)]
    have hgeom : S = (z ^ H - 1) / (z - 1) := by
      dsimp only [S]
      exact geom_sum_eq hz_ne_one H
    rw [hF_re, hgeom, Complex.normSq_eq_norm_sq, norm_div, div_pow]
    have hnum : ‖z ^ H - 1‖ = 2 * |Real.sin (Real.pi * (H : ℝ) * α)| := by
      rw [hz_pow H]
      have h := hnorm_exp_sub_one ((H : ℝ) * α)
      have heq : 2 * Real.pi * Complex.I * (((H : ℝ) * α : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (H : ℂ) * (α : ℂ) := by
        push_cast
        ring
      rw [heq] at h
      rw [h]
      ring_nf
    have hden : ‖z - 1‖ = 2 * |Real.sin (Real.pi * α)| := hnorm_exp_sub_one α
    rw [hnum, hden]
    have hden_ne : (H : ℝ) * Real.sin (Real.pi * α) ≠ 0 := mul_ne_zero hH_ne hsin
    have habs_sq : ∀ x : ℝ, |x| ^ 2 = x ^ 2 := sq_abs
    rw [mul_pow, mul_pow, habs_sq, habs_sq]
    field_simp [hH_ne, hsin]
  have htail : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → (∀ m : ℤ, δ ≤ |α - (m : ℝ)|) →
      F.re ≤ 1 / (4 * (H : ℝ) ^ 2 * δ ^ 2) := by
    intro δ hδ_pos hδ_le hdist
    let m : ℤ := round α
    let t : ℝ := α - (m : ℝ)
    have ht_abs_le : |t| ≤ 1 / 2 := abs_sub_round α
    have ht_abs_ge : δ ≤ |t| := hdist m
    have hsin_eq : |Real.sin (Real.pi * α)| = |Real.sin (Real.pi * t)| := by
      have hα : Real.pi * α = Real.pi * t + (m : ℝ) * Real.pi := by
        dsimp only [t]
        ring
      rw [hα, Real.sin_add_int_mul_pi, abs_mul]
      have hpow : |(-1 : ℝ) ^ m| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [hpow, one_mul]
    have hsin_lb : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
      have harg_nonneg : 0 ≤ Real.pi * |t| := mul_nonneg Real.pi_pos.le (abs_nonneg t)
      have harg_le : Real.pi * |t| ≤ Real.pi / 2 := by
        nlinarith [Real.pi_pos]
      have hj := Real.mul_le_sin harg_nonneg harg_le
      have hLHS : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
        field_simp [Real.pi_ne_zero]
      rw [hLHS] at hj
      have habs_sin : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
        by_cases ht0 : 0 ≤ t
        · rw [abs_of_nonneg ht0]
          exact (abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
            (by rw [abs_of_nonneg ht0] at harg_nonneg; exact harg_nonneg)
            (by rw [abs_of_nonneg ht0] at harg_le; linarith [Real.pi_pos]))).symm
        · have hneg : t < 0 := lt_of_not_ge ht0
          rw [abs_of_neg hneg]
          have hsin_neg : Real.sin (Real.pi * -t) = -Real.sin (Real.pi * t) := by
            rw [mul_neg, Real.sin_neg]
          have hnonneg : 0 ≤ Real.sin (Real.pi * -t) :=
            Real.sin_nonneg_of_nonneg_of_le_pi
              (by rw [abs_of_neg hneg] at harg_nonneg; exact harg_nonneg)
              (by rw [abs_of_neg hneg] at harg_le; linarith [Real.pi_pos])
          rw [hsin_neg] at hnonneg ⊢
          exact (abs_of_nonpos (by linarith)).symm
      rw [habs_sin] at hj
      exact hj
    have hsin_delta : 2 * δ ≤ |Real.sin (Real.pi * α)| := by
      rw [hsin_eq]
      linarith
    have hsin_ne : Real.sin (Real.pi * α) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hsin_delta
      linarith
    rw [hclosed hsin_ne, div_pow]
    have hnum_le : Real.sin (Real.pi * (H : ℝ) * α) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hden_ge : 4 * (H : ℝ) ^ 2 * δ ^ 2 ≤ ((H : ℝ) * Real.sin (Real.pi * α)) ^ 2 := by
      have hsq : (2 * δ) ^ 2 ≤ |Real.sin (Real.pi * α)| ^ 2 := by
        nlinarith [hδ_pos]
      rw [sq_abs] at hsq
      have h1 : 4 * δ ^ 2 ≤ Real.sin (Real.pi * α) ^ 2 := by linarith
      have hHsq : 0 ≤ (H : ℝ) ^ 2 := sq_nonneg (H : ℝ)
      nlinarith
    have hden_pos : 0 < 4 * (H : ℝ) ^ 2 * δ ^ 2 := by positivity
    calc
      Real.sin (Real.pi * (H : ℝ) * α) ^ 2 / ((H : ℝ) * Real.sin (Real.pi * α)) ^ 2
          ≤ 1 / ((H : ℝ) * Real.sin (Real.pi * α)) ^ 2 := by
            exact div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ ≤ 1 / (4 * (H : ℝ) ^ 2 * δ ^ 2) := by
            exact one_div_le_one_div_of_le hden_pos hden_ge
  exact ⟨hF_im, hF_nonneg, hF_le_one, hclosed, htail⟩
