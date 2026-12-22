import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Defs

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical
namespace LWin

private lemma dy_band {δ : ℝ} (hd : 0 < δ) (s : ℝ) :
    ∃ n : ℕ, 2*δ*|s| ≤ 2^n ∧ K δ s ≤ 2*K (δ/2^n) s := by
  have ex : ∃ n : ℕ, 2*δ*|s| ≤ 2^n :=
    (pow_unbounded_of_one_lt (2*δ*|s|) one_lt_two).imp fun _ h => h.le
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
  have upper := Nat.find_spec ex
  have lower : ∀ {k : ℕ}, k < Nat.find ex → ¬ 2*δ*|s| ≤ 2^k := fun h => Nat.find_min ex h
  cases he : Nat.find ex with
  | zero =>
    simp only [pow_zero, div_one]
    linarith [K_nn δ s]
  | succ n =>
    rw [he] at upper lower
    have lo := lt_of_not_ge (lower (Nat.lt_succ_self n))
    rw [pow_succ] at upper
    have hs : s ≠ 0 := by
      rintro rfl
      simp at lo
      exact (by positivity : (0:ℝ) ≤ 2^n).not_gt lo
    let v := Real.pi * (δ / 2^(n+1)) * s
    have hv : |v| = Real.pi * (δ * |s| / (2^n * 2)) := by
      dsimp [v]
      rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi * (δ / 2^(n+1))), pow_succ]
      ring
    have ha : Real.pi / 4 ≤ |v| := by
      rw [hv, div_eq_mul_one_div Real.pi]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hb : |v| ≤ Real.pi / 2 := by
      rw [hv, div_eq_mul_one_div Real.pi]
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hh := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ Real.pi / 4) hb ha
    rw [Real.sin_pi_div_four] at hh
    have hs2 := pow_le_pow_left₀ (by positivity) hh 2
    have eq : Real.sin |v| ^ 2 = Real.sin v ^ 2 := by
      rcases le_total 0 v with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
    rw [eq, div_pow, Real.sq_sqrt (by norm_num)] at hs2
    unfold K
    rw [ite_eq_right hs, ite_eq_right hs, div_pow, div_pow (Real.sin _), ← mul_div_assoc 2]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    change Real.sin (Real.pi * δ * s) ^ 2 ≤ 2 * Real.sin v ^ 2
    nlinarith [Real.sin_sq_le_one (Real.pi * δ * s)]

private lemma dy_height {δ : ℝ} (hd : 0 < δ) (q : ℕ) [NeZero q] (t s : ℝ)
    (n : ℕ) (hu : 2*δ*|s| ≤ 2^n) :
    height q (shift t s) ≤ level q t δ + (n + 2 : ℝ) := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht := abs_add_le t (2 * Real.pi * s)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at ht
  have hs : 2 * Real.pi * |s| ≤ (1 / δ) * (5 * 2^n) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hd]
    calc
      _ = Real.pi * (2*δ*|s|) := by ring
      _ ≤ 5 * 2^n := mul_le_mul (by linarith [Real.pi_lt_four]) hu
        (by positivity) (by norm_num)
  have h1 : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have h2 : 2 + |t| ≤ (3+|t|) * (5*2^n) := by
    nlinarith [abs_nonneg t]
  have h5 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold height level shift
  calc
    _ ≤ Real.log ((q * (3 + |t| + 1/δ)) * (5*2^n)) := by
      apply Real.log_le_log (by positivity)
      rw [mul_assoc (q : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul (3 + |t|)]
      linarith
    _ ≤ _ := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by positivity), Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

private lemma dy_integral (g h : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hg : AEStronglyMeasurable g volume) (gn : ∀ s, 0 ≤ g s)
    (hh : Integrable h) (hn : ∀ s, 0 ≤ h s)
    (hi : ∀ n, Integrable (F n)) (fnn : ∀ n s, 0 ≤ F n s)
    (ht : ∀ s, ∃ n, g s ≤ h s + F n s)
    {C : ℝ} (hc : HasSum (fun n => ∫ s, F n s) C) :
    Integrable g ∧ (∫ s, g s) ≤ (∫ s, h s) + C := by
  have eq : (∫⁻ s, ∑' n, ENNReal.ofReal (F n s)) = ENNReal.ofReal C := by
    rw [lintegral_tsum (f := fun n s => ENNReal.ofReal (F n s))
      (fun n => (hi n).aemeasurable.ennreal_ofReal)]
    rw [← hc.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n => integral_nonneg (fnn n)) hc.summable]
    exact tsum_congr fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (fnn n))).symm
  have bound : (∫⁻ s, ENNReal.ofReal (g s)) ≤ ENNReal.ofReal ((∫ s, h s) + C) := by
    have cn : 0 ≤ C := hc.nonneg (fun n => integral_nonneg (fnn n))
    rw [ENNReal.ofReal_add (integral_nonneg hn) cn, ← eq,
      ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hn),
      ← lintegral_add_left' hh.aemeasurable.ennreal_ofReal]
    apply lintegral_mono
    intro s
    obtain ⟨n,hn'⟩ := ht s
    apply (ENNReal.ofReal_le_ofReal hn').trans
    rw [ENNReal.ofReal_add (hn s) (fnn n s)]
    exact add_le_add le_rfl (le_tsum (fun i => ENNReal.ofReal (F i s)) n)
  have gint : Integrable g :=
    ⟨hg, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall gn)).2
      (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨gint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal gint (Eventually.of_forall gn)] at bound
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg hn)
    (hc.nonneg fun n => integral_nonneg (fnn n)))).mp bound

private lemma dy_cost (δ m : ℝ) :
    HasSum (fun n : ℕ => 2 * (n + 2 : ℝ) * (δ / 2^n * m)) (12 * δ * m) := by
  have hr : ‖(1/2:ℝ)‖ < 1 := by norm_num
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h2 := hasSum_geometric_of_norm_lt_one hr
  have ht := (h1.add (h2.mul_left 2)).mul_left (2*δ*m)
  convert ht using 1
  · ext n
    simp only [one_div, inv_pow]
    ring
  · ring

theorem dyadic {δ : ℝ} (hd : 0 < δ) (q : ℕ) [NeZero q] (t : ℝ)
    (f : ℝ → ℝ) (hf : ∀ s, 0 ≤ f s) {m : ℝ} (hm : 0 ≤ m)
    (hi : ∀ b : ℝ, 0 < b → b ≤ δ →
      Integrable (fun s => f s * K b s) ∧ (∫ s, f s * K b s) = b * m) :
    Integrable (fun s => f s * K δ s * height q (shift t s)) ∧
    (∫ s, f s * K δ s * height q (shift t s)) ≤ δ*m*(level q t δ + 13)
    := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : 0 ≤ level q t δ := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t, one_div_pos.mpr hd])
  have hH (s : ℝ) : 0 ≤ height q (shift t s) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg (shift t s)])
  have hmH : Measurable (fun s => height q (shift t s)) := by
    unfold height shift
    fun_prop
  let F := fun (n : ℕ) (s : ℝ) => 2 * (n + 2 : ℝ) * (f s * K (δ / 2^n) s)
  have hi' (n : ℕ) := hi (δ / 2^n) (by positivity)
    (div_le_self hd.le (one_le_pow₀ (by norm_num)))
  have hc : HasSum (fun n => ∫ s, F n s) (12 * δ * m) := by
    have eq (n : ℕ) : (∫ s, F n s) = 2 * (n + 2 : ℝ) * (δ / 2^n * m) := by
      dsimp only [F]
      rw [integral_const_mul, (hi' n).2]
    simp_rw [eq]
    exact dy_cost δ m
  obtain ⟨h0,he⟩ := hi δ hd le_rfl
  have hn (s : ℝ) := mul_nonneg (hf s) (K_nn δ s)
  have ht (s : ℝ) : ∃ n, f s * K δ s * height q (shift t s) ≤
      f s * K δ s * level q t δ + F n s := by
    obtain ⟨n,hu,hk⟩ := dy_band hd s
    refine ⟨n, ?_⟩
    apply (mul_le_mul_of_nonneg_left (dy_height hd q t s n hu) (hn s)).trans
    rw [mul_add]
    apply add_le_add le_rfl
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (hf s))
      (by positivity : (0:ℝ) ≤ n + (2:ℝ))).trans
    dsimp only [F]
    exact le_of_eq (by ring)
  obtain ⟨ig,bg⟩ := dy_integral (fun s => f s * K δ s * height q (shift t s))
    (fun s => f s * K δ s * level q t δ) F
    (h0.aestronglyMeasurable.mul hmH.aestronglyMeasurable)
    (fun s => mul_nonneg (hn s) (hH s)) (h0.mul_const _)
    (fun s => mul_nonneg (hn s) hL) (fun n => (hi' n).1.const_mul _)
    (fun n s => mul_nonneg (by positivity) (mul_nonneg (hf s) (K_nn ..))) ht hc
  refine ⟨ig, bg.trans ?_⟩
  rw [integral_mul_const, he]
  nlinarith [mul_nonneg hd.le hm]

end LWin
