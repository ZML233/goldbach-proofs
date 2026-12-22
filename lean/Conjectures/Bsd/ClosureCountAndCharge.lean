import Mathlib

theorem Conjectures.Bsd.ClosureCountAndCharge : (by
  classical
  exact
    (∀ {X : Type*} {I : Type*} {R : Type*} [Fintype X] [Fintype I] [Fintype R] [Nonempty R]
          {n : ℕ} (b : X → I) (w : I → ℝ)
          (hw : ∑ x : X, Real.exp (-w (b x)) ≤ (Fintype.card R : ℝ))
          (S : Finset (Fin n → X)) (c : ℝ)
          (hS : ∀ y ∈ S, ∑ i : Fin n, w (b (y i)) = c) (hSne : S.Nonempty),
          Real.log (S.card : ℝ) ≤ (n : ℝ) * Real.log (Fintype.card R) + c) ∧
        (∀ {n w j m hot d t u D x R Δ : ℝ},
          0 < n → 0 ≤ w → 0 < d → 0 < t → 0 ≤ u →
          w * n * (m - u) - n * hot ≤
            (2 * d * w - t / 2 + t ^ 2 / d) * max (n * R) D →
          n * (m - j - u) ≤ 2 * d * D →
          D ≤ n * (R + Δ) →
          D ≤ n * x →
          R ≤ x →
          w * j - hot + t / 2 * R ≤
            w * (2 * d * Δ + 2 * u + 2 * |j + 2 * d * R - m|) + t ^ 2 / d * x)) := by
  classical
  constructor
  · intro X I R _ _ _ _ n b w hw S c hS hSne
    have hcard : (0 : ℝ) < Fintype.card R := by positivity
    have hp : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
    rw [Real.log_le_iff_le_exp hp, Real.exp_add, Real.exp_nat_mul, Real.exp_log hcard,
      ← div_le_iff₀ (Real.exp_pos c), div_eq_mul_inv, ← Real.exp_neg]
    calc
      _ = ∑ y ∈ S, ∏ i, Real.exp (-w (b (y i))) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl ?_
        intro y hy
        rw [← Real.exp_sum, Finset.sum_neg_distrib, hS y hy]
      _ ≤ ∑ y : Fin n → X, ∏ i, Real.exp (-w (b (y i))) :=
        Finset.sum_le_univ_sum_of_nonneg (fun y => Finset.prod_nonneg
          (fun _ _ => (Real.exp_pos _).le))
      _ = (∑ x, Real.exp (-w (b x))) ^ n := by
        rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => Real.exp (-w (b x)))]
        simp
      _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hw n
  · intro n w j m hot d t u D x R Δ hn hw hd ht hu hmain hlo hΔ hx hR
    let a := j + 2 * d * R - m
    let M := max (n * R) D
    have ha : a ≤ |a| := le_abs_self _
    have hM : 2 * d * M ≤ n * (2 * d * (R + Δ) + u + |a|) := by
      rcases max_choice (n * R) D with h | h
      · have hb := mul_le_mul_of_nonneg_left hΔ hd.le
        unfold M
        rw [h]
        have h' := mul_le_mul_of_nonneg_left ha hn.le
        unfold a at h' ⊢
        linarith only [hb, hlo, h']
      · unfold M
        rw [h]
        have hb := mul_le_mul_of_nonneg_left hΔ hd.le
        linarith only [hb, mul_nonneg hn.le hu, mul_nonneg hn.le (abs_nonneg a)]
    have hm : n * R ≤ M := le_max_left _ _
    have hx' : M ≤ n * x := max_le (mul_le_mul_of_nonneg_left hR hn.le) hx
    have hj : n * (j - (m - u)) + 2 * d * M ≤ n * (2 * d * Δ + 2 * u + 2 * |a|) := by
      have h' := mul_le_mul_of_nonneg_left ha hn.le
      unfold a at h' hM ⊢
      linarith only [hM, h']
    apply (mul_le_mul_iff_right₀ hn).mp
    change w * n * (m - u) - n * hot ≤ (2 * d * w - t / 2 + t ^ 2 / d) * M at hmain
    have h' := mul_le_mul_of_nonneg_left hj hw
    unfold a at h'
    linarith only [hmain, h', mul_le_mul_of_nonneg_left hm ht.le,
      mul_le_mul_of_nonneg_left hx' (div_nonneg (sq_nonneg t) hd.le)]
