import Conjectures.TriangleLogSaving.Fb13.FBRam
import Conjectures.TriangleLogSaving.Fb13.Convolution

noncomputable section
namespace FB
open scoped Classical
open Finset Filter
open Real (log)

private def goldTheta (j : ℕ) : ℂ := theta j

private def goldCut (a b : ℕ) (u : ℕ → ℂ) (j : ℕ) : ℂ :=
  if j ∈ Ioc a b then u j else 0

private def goldErr (X a b : ℕ) : ℕ → ℂ :=
  goldCut a b (fun j => goldTheta j - ram (cap X) j)

private def goldConv (u v : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n+1), u j * v (n-j)

private theorem goldCut_sum {a b N : ℕ} (hb : b < N) (u v : ℕ → ℂ) :
    (∑ j ∈ range N, goldCut a b u j * v j) = ∑ j ∈ Ioc a b, u j * v j := by
  have hs : Ioc a b ⊆ range N := fun _ hj => mem_range.mpr ((mem_Ioc.mp hj).2.trans_lt hb)
  rw [← sum_subset hs]
  · refine sum_congr rfl fun j hj => ?_
    rw [goldCut, ite_eq_left hj]
  · intro j _ hj
    rw [goldCut, ite_eq_right hj, zero_mul]

private theorem goldConv_comm (u v : ℕ → ℂ) (n : ℕ) :
    goldConv u v n = goldConv v u n := by
  unfold goldConv
  rw [← sum_range_reflect (fun j => u j * v (n-j))]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega : j ≤ n), mul_comm]

private theorem goldConv_split {X a b n : ℕ} (hb : b ≤ hi n) (hn : n ∈ ev X) :
    (psum n a b : ℂ) - (∑ j ∈ Ioc a b, ram (cap X) j * ram (cap (2*X)) (n-j)) =
      goldConv (goldErr X a b) goldTheta n +
      goldConv (goldErr (2*X) ((2*X)/4-1) (2*X-1)) (goldCut a b (ram (cap X))) n := by
  obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp (mem_filter.mp hn).1
  unfold hi at hb
  have hbn : b < n+1 := by omega
  rw [goldConv_comm _ (goldCut a b (ram (cap X))), goldConv, goldConv, goldErr]
  rw [goldCut_sum hbn _ (fun j => goldTheta (n-j)),
    goldCut_sum hbn _ (fun j => goldErr (2*X) ((2*X)/4-1) (2*X-1) (n-j))]
  rw [psum, Complex.ofReal_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_Ioc.mp hj).2
  have hk : n-j ∈ Ioc ((2*X)/4-1) (2*X-1) := mem_Ioc.mpr (by omega)
  rw [goldErr, goldCut, ite_eq_left hk, Complex.ofReal_mul]
  unfold goldTheta
  ring

private theorem goldReal (t d : ℝ) (z : ℂ) :
    |t - z.re * d| ≤ ‖(t:ℂ) - z * (d:ℂ)‖ := by
  simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    mul_zero, sub_zero] using Complex.abs_re_le_norm ((t:ℂ) - z * (d:ℂ))

private theorem gold_point {X a b n : ℕ} (hb : b ≤ hi n) (hn : n ∈ ev X)
    (h : ‖(∑ j ∈ Ioc a b, ram (cap X) j * ram (cap (2*X)) (n-j)) -
       diag (cap X) n * (((b:ℝ)-a:ℝ):ℂ)‖ ≤ PF.save X 25) :
    |psum n a b - sig X n * ((b:ℝ)-a)| ≤
      ‖goldConv (goldErr X a b) goldTheta n‖ +
      ‖goldConv (goldErr (2*X) ((2*X)/4-1) (2*X-1)) (goldCut a b (ram (cap X))) n‖ +
      PF.save X 25 := by
  refine (goldReal _ _ (diag (cap X) n)).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ Ioc a b,
    ram (cap X) j * ram (cap (2*X)) (n-j)) _).trans ?_
  rw [goldConv_split hb hn]
  exact add_le_add (norm_add_le _ _) h

private theorem gold_theta_energy {X : ℕ} (hx : 2 ≤ X) (hl : 8 ≤ log X) :
    (∑ i ∈ range (2*X), ‖goldTheta i‖^2) ≤ (X:ℝ)*(log X)^130 := by
  have hx' : (2:ℝ) ≤ X := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hl' : 1 ≤ log X := by linarith
  have hθ (i : ℕ) (hi : i ∈ range (2*X)) : ‖goldTheta i‖ ≤ 2*log X := by
    unfold goldTheta theta
    split
    next h =>
      have hi' : (1:ℝ) ≤ i := by exact_mod_cast h.one_le
      have hi'' : (i:ℝ) ≤ 2*X := by exact_mod_cast (mem_range.mp hi).le
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hi')]
      refine (Real.log_le_log (by linarith) hi'').trans ?_
      rw [Real.log_mul (by norm_num) hp.ne', two_mul]
      exact add_le_add (Real.log_le_log (by norm_num) hx') le_rfl
    next =>
      rw [Complex.ofReal_zero, norm_zero]
      linarith
  calc
    _ ≤ ∑ _i ∈ range (2*X), (2*log X)^2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ (norm_nonneg _) (hθ i hi) 2
    _ = (X:ℝ) * (8 * (log X)^2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ (X:ℝ) * (log X * (log X)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) hp.le
    _ = (X:ℝ) * (log X)^3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl' (by decide)) hp.le

private theorem gold_ram_energy {X : ℕ}
    (he : (∑ x ∈ range (2*X), ‖ram (cap X) x‖^2) ≤ (X:ℝ)*(log X)^130)
    (a b : ℕ) :
    (∑ x ∈ range (2*X), ‖goldCut a b (ram (cap X)) x‖^2) ≤ (X:ℝ)*(log X)^130 := by
  refine le_trans (sum_le_sum ?_) he
  intro i _
  unfold goldCut
  split
  · exact le_rfl
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private theorem gold_save {X Y : ℕ} (hx : 2 ≤ X) (hl : 8 ≤ log X)
    (hxy : X ≤ Y) (hyx : Y ≤ 2*X) :
    PF.save Y 100 ≤ 2 * PF.save X 100 := by
  have h₁ : (X:ℝ) ≤ Y := by exact_mod_cast hxy
  have h₂ : (Y:ℝ) ≤ 2*X := by exact_mod_cast hyx
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hl' : 0 < log X := by linarith
  have hm := pow_le_pow_left₀ hl'.le (Real.log_le_log hx' h₁) 100
  unfold PF.save
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by positivity) hm).trans
    (div_le_div_of_nonneg_right h₂ (by positivity))

private theorem gold_conv_cost (x l : ℝ) (hl : 8 ≤ l) :
    x * (2*(x/l^100))^2 * (x*l^130) ≤ (x^2/l^25)^2 := by
  have hp : 0 < l := by linarith
  have h₁ : 1 ≤ l := by linarith
  have h₂ : 4 ≤ l^20 :=
    (show 4 ≤ l by linarith).trans (le_self_pow₀ h₁ (by decide))
  calc
    _ = (x^2/l^25)^2 * (4/l^20) := by field_simp; norm_num
    _ ≤ _ := mul_le_of_le_one_right (sq_nonneg _) ((div_le_one (by positivity)).mpr h₂)

private theorem gold_conv_bound {X Y a b : ℕ} (hx : 2 ≤ X) (hl : 8 ≤ log X)
    (hxy : X ≤ Y) (hyx : Y ≤ 2*X) (hb : b < 2*X)
    (hf : ∀ α : ℝ,
      ‖∑ j ∈ Ioc a b, ((theta j : ℂ) - ram (cap Y) j) * PF.phase α j‖ ≤ PF.save Y 100)
    (g : ℕ → ℂ) (hg : (∑ i ∈ range (2*X), ‖g i‖^2) ≤ (X:ℝ)*(log X)^130) :
    (∑ n ∈ ev X, ‖goldConv (goldErr Y a b) g n‖) ≤ (X:ℝ)^2 / (log X)^25 := by
  have hp : 0 < log X := by linarith
  have hf' (α : ℝ) :
      ‖∑ j ∈ range (2*X), goldErr Y a b j * PF.phase α j‖ ≤ 2 * PF.save X 100 := by
    rw [goldErr, goldCut_sum hb]
    exact (hf α).trans (gold_save hx hl hxy hyx)
  apply le_of_sq_le_sq _ (by positivity)
  refine (conv_l1 (goldErr Y a b) g hf').trans ?_
  exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans (gold_conv_cost X (log X) hl)

private theorem gold_finish_cost (x l : ℝ) (hl : 8 ≤ l) :
    x^2/l^25 + x^2/l^25 + x^2/l^25 ≤ x^2/l^20 := by
  have hp : 0 < l := by linarith
  have h₁ : 1 ≤ l := by linarith
  have h₂ : 3 ≤ l^5 :=
    (show 3 ≤ l by linarith).trans (le_self_pow₀ h₁ (by decide))
  calc
    _ = 3 * (x^2/l^25) := by ring
    _ ≤ l^5 * (x^2/l^25) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = _ := by field_simp

private theorem gold_total {X : ℕ} (hl : 8 ≤ log X) (s : Finset ℕ) (hs : s ⊆ ev X)
    (d : ℕ → ℝ) (u v : ℕ → ℂ)
    (hd : ∀ n ∈ s, |d n| ≤ ‖u n‖ + ‖v n‖ + PF.save X 25)
    (hu : (∑ n ∈ ev X, ‖u n‖) ≤ (X:ℝ)^2 / (log X)^25)
    (hv : (∑ n ∈ ev X, ‖v n‖) ≤ (X:ℝ)^2 / (log X)^25) :
    (∑ n ∈ s, |d n|) ≤ (X:ℝ)^2 / (log X)^20 := by
  have hp : 0 < log X := by linarith
  have hcard : ((ev X).card:ℝ) ≤ X := by
    apply Nat.cast_le.mpr
    refine (card_le_card (filter_subset Even (Ico X (2*X)))).trans ?_
    rw [Nat.card_Ico]
    omega
  have hc : (∑ _n ∈ ev X, PF.save X 25) ≤ (X:ℝ)^2 / (log X)^25 := by
    rw [sum_const, nsmul_eq_mul, PF.save, sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hsav : 0 ≤ PF.save X 25 := by unfold PF.save; positivity
  refine (sum_le_sum hd).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro n _ _
    exact add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hsav
  · rw [sum_add_distrib, sum_add_distrib]
    exact (add_le_add (add_le_add hu hv) hc).trans (gold_finish_cost X (log X) hl)

theorem gold_fixed (hs : SmoothPrime) (he : EnergyPrime) (hp : PairMain) : FixedGold sig := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hs
  filter_upwards [he, hp, eventually_ge_atTop N, eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)]
    with X hE hP hX hx hl a b hab
  have hl' : 8 ≤ log X := hl
  have hb : b < 2*X := by
    have := hab.2.2
    omega
  have h₂ : PF.span (2*X) ((2*X)/4-1) (2*X-1) := by unfold PF.span; omega
  refine gold_total hl' _ (filter_subset _ _) (fun n => psum n a b - sig X n * ((b:ℝ)-a))
    (goldConv (goldErr X a b) goldTheta)
    (goldConv (goldErr (2*X) ((2*X)/4-1) (2*X-1)) (goldCut a b (ram (cap X)))) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn',hbn⟩ := mem_filter.mp hn
    exact gold_point hbn hn' (hP a b n hab hbn hn')
  · exact gold_conv_bound hx hl' le_rfl (by omega) hb (fun α => hN X hX α a b hab)
      goldTheta (gold_theta_energy hx hl')
  · exact gold_conv_bound hx hl' (by omega) le_rfl (by omega)
      (fun α => hN (2*X) (by omega) α _ _ h₂) _ (gold_ram_energy hE a b)

end FB
end
