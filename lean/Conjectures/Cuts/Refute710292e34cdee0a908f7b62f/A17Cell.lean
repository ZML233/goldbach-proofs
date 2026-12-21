import Conjectures.Cuts.Refute710292e34cdee0a908f7b62f.A17Window

section Sourcefreeze
noncomputable section
namespace V17

private lemma avf_min (x y c : ℝ) : |min x c - min y c| ≤ |x - y| := by
  simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x-y))]
    using abs_min_sub_min_le_max x c y c

private lemma avf_cos (x y : ℝ) :
    |Real.cos (Real.pi*x/2)^2 - Real.cos (Real.pi*y/2)^2| ≤ 4*|x-y| := by
  let a := Real.pi*x/2
  let b := Real.pi*y/2
  have hsum : |Real.cos a + Real.cos b| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one a, Real.abs_cos_le_one b])
  have hab : |a-b| ≤ 2*|x-y| := by
    rw [show a-b = Real.pi/2*(x-y) by dsimp [a,b]; ring, abs_mul,
      abs_of_pos (show 0 < Real.pi/2 by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul hsum ((Real.abs_cos_sub_cos_le a b).trans hab)
    (abs_nonneg _) (by norm_num)).trans (by linarith)

private lemma avf_cut (x : ℝ) :
    cut x = Real.cos (Real.pi * min (max (|x|-1) 0) 1 / 2)^2 := by
  unfold cut
  split
  next hx => rw [max_eq_right (by linarith : |x|-1 ≤ 0), min_eq_left (by norm_num)]; simp
  next hx =>
      rw [max_eq_left (by linarith : 0 ≤ |x|-1)]
      split
      next h => rw [min_eq_left (by linarith : |x|-1 ≤ 1)]
      next h => rw [min_eq_right (by linarith : 1 ≤ |x|-1), mul_one, Real.cos_pi_div_two]; norm_num

lemma cut_lip (x y : ℝ) : |cut x - cut y| ≤ 4*|x-y| := by
  rw [avf_cut, avf_cut]
  refine (avf_cos _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (avf_min _ _ _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le_abs_sub _ _

lemma cut_mem (x : ℝ) : cut x ∈ Set.Icc (0:ℝ) 1 := by
  rw [avf_cut]
  exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩

private lemma avf_exp_le {x : ℝ} (hx : x ≤ 2) : Real.exp x ≤ 10 := by
  refine (Real.exp_le_exp.mpr hx).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]

private lemma avf_exp_sub {x y : ℝ} (hx : x ≤ 2) :
    Real.exp x - Real.exp y ≤ 10*|x-y| := by
  have hy := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at hy
  calc
    _ ≤ Real.exp x * (x-y) := by linarith only [hy]
    _ ≤ Real.exp x * |x-y| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (avf_exp_le hx) (abs_nonneg _)

private lemma avf_exp_lip (x y : ℝ) :
    |Real.exp (min (-x) 2) - Real.exp (min (-y) 2)| ≤ 10*|x-y| := by
  have aux : |min (-x) 2 - min (-y) 2| ≤ |x-y| := by
    refine (avf_min _ _ _).trans ?_
    rw [neg_sub_neg, abs_sub_comm]
  refine (abs_sub_le_iff.mpr ⟨avf_exp_sub (min_le_right _ _), ?_⟩).trans
    (mul_le_mul_of_nonneg_left aux (by norm_num))
  rw [abs_sub_comm]
  exact avf_exp_sub (min_le_right _ _)

private lemma avf_damp (x : ℝ) : damp x = cut x * Real.exp (min (-x) 2) := by
  unfold damp
  by_cases hx : -x ≤ 2
  · rw [min_eq_left hx]
  have ht : 2 ≤ |x| := by linarith [neg_le_abs x]
  simp [cut, not_le.mpr (show 1 < |x| by linarith), not_lt.mpr ht]

lemma damp_abs_le (x : ℝ) : |damp x| ≤ 10 := by
  rw [avf_damp, abs_mul, abs_of_nonneg (cut_mem x).1, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (cut_mem x).2).trans
    (avf_exp_le (min_le_right _ _))

lemma damp_lip (x y : ℝ) : |damp x - damp y| ≤ 50*|x-y| := by
  rw [avf_damp, avf_damp]
  refine (abs_sub_le _ (cut y * Real.exp (min (-x) 2)) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (cut_mem y).1]
  have h₁ := mul_le_mul (cut_lip x y) (avf_exp_le (min_le_right (-x) 2))
    (Real.exp_pos _).le (by positivity)
  have h₂ := mul_le_mul (cut_mem y).2 (avf_exp_lip x y) (abs_nonneg _) zero_le_one
  linarith only [h₁, h₂]

lemma bump_mem (K j : ℕ) (z : ℂ) : bump K j z ∈ Set.Icc (0:ℝ) 1 := by
  unfold bump
  dsimp only
  split
  · exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma bump_near {K j : ℕ} {z : ℂ} {δ : ℝ} (hl : 4 ≤ lam K)
    (hz : |z.re - center K j| ≤ δ) (hd : δ ≤ 1) :
    |bump K j z - 1| ≤ 10*δ := by
  have hp : 0 < lam K := by linarith
  have hd0 := (abs_nonneg _).trans hz
  let s := (z.re - center K j) / lam K
  have hs : |s| ≤ δ / 4 := by
    dsimp [s]
    rw [abs_div, abs_of_pos hp]
    exact div_le_div₀ hd0 hz (by norm_num) hl
  have hs' : |s| < 1 := by linarith
  change |(if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0) - 1| ≤ 10*δ
  rw [ite_eq_left hs']
  have hc := avf_cos s 0
  simp only [mul_zero, zero_div, Real.cos_zero, one_pow, sub_zero] at hc
  linarith only [hc, hs, hd0]

private lemma avf_e_add (x y : ℝ) : e (x+y) = e x * e y := by
  unfold e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

lemma freeze_e_lip (x y : ℝ) : ‖e x - e y‖ ≤ |x-y| := by
  have hid : e x - e y = (e (x-y) - 1)*e y := by
    rw [sub_mul, ← avf_e_add, sub_add_cancel, one_mul]
  rw [hid, norm_mul, show ‖e y‖ = 1 from Complex.norm_exp_I_mul_ofReal y, mul_one]
  simpa only [e, Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x-y)

lemma freeze_joint (v w x y : ℝ) :
    ‖(damp v : ℂ)*e x - (damp w : ℂ)*e y‖ ≤ 50*|v-w| + 10*|x-y| := by
  rw [← sub_add_sub_cancel ((damp v : ℂ)*e x) ((damp w : ℂ)*e x) ((damp w : ℂ)*e y)]
  refine (norm_add_le _ _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    show ‖e x‖ = 1 from Complex.norm_exp_I_mul_ofReal x, mul_one]
  exact add_le_add (damp_lip v w)
    (mul_le_mul (damp_abs_le w) (freeze_e_lip x y) (norm_nonneg _) (by norm_num))

lemma freeze_im {K : ℕ} {z : ℂ} (hh : 10 ≤ h K) (hz : |baseL K * z.im| ≤ 2) :
    h K * |z.im| ≤ 1 := by
  unfold baseL at hz
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2*h K + 10)] at hz
  linarith [abs_nonneg z.im]

lemma freeze_root_bound {K : ℕ} {z : ℂ} {u m b c : ℝ} (hh : 10 ≤ h K)
    (hu : 0 ≤ u) (hum : u ≤ m) (hz : |baseL K * z.im| ≤ 2)
    (hb : |h K * (z.re-b)| ≤ Real.pi) :
    ‖(damp ((2*h K+u)*z.im) : ℂ)*e ((2*h K+u)*z.re)*e (-(u*c)) -
      (damp (2*h K*z.im) : ℂ)*e (2*h K*z.re)*e (u*(b-c))‖ ≤ 90*m/h K := by
  have hp : 0 < h K := by linarith
  have hi := freeze_im hh hz
  rw [abs_mul, abs_of_pos hp] at hb
  have hv : |(2*h K+u)*z.im - 2*h K*z.im| ≤ m / h K := by
    rw [add_mul, add_sub_cancel_left, abs_mul, abs_of_nonneg hu, le_div_iff₀ hp,
      mul_assoc, mul_comm |z.im|]
    exact (mul_le_of_le_one_right hu hi).trans hum
  have hx : |(2*h K+u)*z.re + -(u*c) - (2*h K*z.re + u*(b-c))| ≤ 4*m/h K := by
    rw [show (2*h K+u)*z.re + -(u*c) - (2*h K*z.re + u*(b-c)) = u*(z.re-b) by ring,
      abs_mul, abs_of_nonneg hu, le_div_iff₀ hp, mul_assoc, mul_comm |z.re-b|, mul_comm 4]
    exact mul_le_mul hum (hb.trans Real.pi_lt_four.le)
      (mul_nonneg hp.le (abs_nonneg _)) (hu.trans hum)
  rw [mul_assoc, mul_assoc (damp (2*h K*z.im) : ℂ), ← avf_e_add, ← avf_e_add]
  refine (freeze_joint _ _ _ _).trans ?_
  calc
    _ ≤ 50*(m/h K) + 10*(4*m/h K) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
        (mul_le_mul_of_nonneg_left hx (by norm_num))
    _ = _ := by ring

lemma freeze_root {K : ℕ} {z : ℂ} {u m b c : ℝ} (hh : 10 ≤ h K)
    (hu : 10 ≤ u) (hum : u ≤ m) (_hm : m ≤ h K) (hz : |baseL K * z.im| ≤ 2)
    (hb : |h K * (z.re-b)| ≤ Real.pi) :
    ‖(damp ((2*h K+u)*z.im) : ℂ)*e ((2*h K+u)*z.re)*e (-(u*c)) -
      (damp (2*h K*z.im) : ℂ)*e (2*h K*z.re)*e (u*(b-c))‖ ≤ 200*m/h K := by
  have hu0 : 0 ≤ u := by linarith
  exact (freeze_root_bound (c := c) hh hu0 hum hz hb).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (hu0.trans hum)) (by linarith))

end V17
end
end Sourcefreeze

section Sourcephase
noncomputable section
open Finset
open scoped ComplexConjugate
namespace V17

/-- Error in the quadratic polynomial used for the two vanishing moments. -/
theorem phase_ratio_error {q z : ℂ} (hq : ‖q‖ ≤ 4/25) (hz : ‖z‖ = 1) :
    ‖z * (star (1 + q/z) / (1 + q/z)) - (z + z^2 * star q - q)‖ ≤ ‖q‖/2 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hs : star z = z⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    change z * conj z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hb : 1 - ‖q‖ ≤ ‖1 + q/z‖ := by
    have ht := norm_sub_le (1 + q/z) (q/z)
    rw [add_sub_cancel_right, norm_one, norm_div, hz, div_one] at ht
    linarith
  have hp : 0 < ‖1 + q/z‖ := by linarith
  have hd := norm_pos_iff.mp hp
  have hid : z * (star (1 + q/z) / (1 + q/z)) - (z + z^2 * star q - q) =
      (q - z^2 * star q) * (q/z) / (1 + q/z) := by
    rw [star_add, star_one, star_div₀, hs, div_inv_eq_mul, ← mul_div_assoc,
      eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    field_simp
    ring
  rw [hid, norm_div, norm_mul, norm_div, hz, div_one]
  apply (div_le_iff₀ hp).mpr
  have he := norm_sub_le q (z^2 * star q)
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, norm_star] at he
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg q)).trans ?_
  have hlin : 4 * ‖q‖ ≤ ‖1 + q/z‖ := by linarith
  linarith only [mul_le_mul_of_nonneg_left hlin (norm_nonneg q)]

/-- The estimate holds on any finite set with the prescribed moments. -/
theorem phase_ratio_average {ι : Type*} (s : Finset ι) (W : ι → ℝ) (z : ι → ℂ)
    (q : ℂ) (hq : ‖q‖ ≤ 4/25)
    (hw : ∀ i ∈ s, 0 ≤ W i) (hz : ∀ i ∈ s, ‖z i‖ = 1)
    (hm : ∑ i ∈ s, W i = 1)
    (h1 : ∑ i ∈ s, (W i : ℂ) * z i = 0)
    (h2 : ∑ i ∈ s, (W i : ℂ) * z i ^ 2 = 0) :
    ‖q‖/2 ≤ ‖∑ i ∈ s, (W i : ℂ) * (z i * (star (1 + q/z i) / (1 + q/z i)))‖ := by
  have hm' : ∑ i ∈ s, (W i : ℂ) = 1 := by exact_mod_cast hm
  have hpoly : ∑ i ∈ s, (W i : ℂ) * (z i + z i ^ 2 * star q - q) = -q := by
    simp only [mul_sub, mul_add, ← mul_assoc, sum_sub_distrib,
      sum_add_distrib, ← sum_mul, hm', h1, h2, zero_mul, one_mul, add_zero, zero_sub]
  let S := ∑ i ∈ s, (W i : ℂ) * (z i * (star (1 + q/z i) / (1 + q/z i)))
  have herr : ‖S - (-q)‖ ≤ ‖q‖/2 := by
    unfold S
    rw [← hpoly, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, W i * (‖q‖/2) := by
        refine sum_le_sum ?_
        intro i hi
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
        exact mul_le_mul_of_nonneg_left (phase_ratio_error hq (hz i hi)) (hw i hi)
      _ = ‖q‖/2 := by rw [← sum_mul, hm, one_mul]
  have ht := norm_sub_le S (S - (-q))
  rw [sub_sub_cancel, norm_neg] at ht
  change ‖q‖/2 ≤ ‖S‖
  linarith only [ht, herr]


/-- Relative sizes of the two complex amplitudes on the success event. -/
theorem amp_phase_bounds {K : ℕ} {ε : ℝ} {A D : ℂ}
    (hB : 0 < B K ε) (had : amp K ε A D) :
    A ≠ 0 ∧ 1/1600 ≤ ‖D/A‖ ∧ ‖D/A‖ ≤ 4/25 := by
  obtain ⟨ha, ha', hd, hd'⟩ := had
  have hb := Real.sqrt_pos.2 hB
  have hA : 0 < ‖A‖ := by linarith only [ha, hb]
  rw [norm_div]
  exact ⟨norm_pos_iff.mp hA, (le_div_iff₀ hA).mpr (by linarith only [ha', hd]),
    (div_le_iff₀ hA).mpr (by linarith only [ha, hd'])⟩

/-- Pull out the constant phase of A from the entire weighted sum. -/
theorem ideal_phase_lower (G : ℂ → ℂ) (K : ℕ) (ε c : ℝ) (A D : ℂ)
    (hB : 0 < B K ε) (had : amp K ε A D)
    (hw : ∀ r ∈ grid (P K), 0 ≤ wt (P K) (M K ε) r)
    (hz : ∀ r ∈ grid (P K), ‖zed (P K) (M K ε) r‖ = 1)
    (hm : ∑ r ∈ grid (P K), wt (P K) (M K ε) r = 1)
    (h1 : ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r = 0)
    (h2 : ∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r ^ 2 = 0) :
    1/3200 ≤ ‖∑ r ∈ grid (P K), (wt (P K) (M K ε) r : ℂ) * zed (P K) (M K ε) r *
      ideal G K c (A + D / zed (P K) (M K ε) r)‖ := by
  obtain ⟨hA, hlo, hhi⟩ := amp_phase_bounds hB had
  have hu : ‖ideal G K c A‖ = 1 := by
    unfold ideal e
    rw [norm_mul, norm_neg, Complex.norm_exp_I_mul_ofReal, norm_div, norm_star,
      div_self (norm_ne_zero_iff.mpr hA), one_mul]
  have hfactor (z : ℂ) : ideal G K c (A + D/z) =
      ideal G K c A * (star (1 + (D/A)/z) / (1 + (D/A)/z)) := by
    have ha : A + D/z = A * (1 + (D/A)/z) := by
      rw [mul_add, mul_one, ← mul_div_assoc, mul_div_cancel₀ _ hA]
    rw [ha]
    unfold ideal
    rw [star_mul, mul_comm (star (1 + (D/A)/z)) (star A),
      mul_assoc _ (star A / A) _, div_mul_div_comm]
  let W := wt (P K) (M K ε)
  let z := zed (P K) (M K ε)
  have hsum : (∑ r ∈ grid (P K), (W r : ℂ) * z r * ideal G K c (A + D / z r)) =
      ideal G K c A * ∑ r ∈ grid (P K),
        (W r : ℂ) * (z r * (star (1 + (D/A)/z r) / (1 + (D/A)/z r))) := by
    rw [mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [hfactor]
    ring
  rw [hsum, norm_mul, hu, one_mul]
  exact le_trans (by linarith only [hlo] : (1:ℝ)/3200 ≤ ‖D/A‖/2)
    (phase_ratio_average (grid (P K)) W z (D/A) hhi hw hz hm h1 h2)

end V17
end
end Sourcephase
