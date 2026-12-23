import Conjectures.TriangleLogSaving.Bi02.Defs
import Conjectures.TriangleLogSaving.Bi02.Gap
import Conjectures.TriangleLogSaving.Bi02.Recovery
import Conjectures.TriangleLogSaving.Bi02.Shift
import Conjectures.TriangleLogSaving.Bn04.UpperGrowth
import Conjectures.TriangleLogSaving.Bn04.UpperSeries

noncomputable section
namespace VariationBN04
open VariationBI MeasureTheory Filter Topology Set
open scoped Classical

private lemma wave_add (n : ℕ) (a b : ℝ) :
    wave n (a + b) = wave n a * wave n b := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma wave_cross_shift (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hne : n ≠ m)
    (Y T : ℝ) (hT : 0 < T) :
    ‖∫ t in Y..(Y + T), wave n t * star (wave m t)‖ ≤ 4 * (n : ℝ) := by
  have hsub : (∫ t in Y..(Y + T), wave n t * star (wave m t)) =
      ∫ u in (0 : ℝ)..T, wave n (u + Y) * star (wave m (u + Y)) := by
    simpa [zero_add, add_comm] using
      (intervalIntegral.integral_comp_add_right
        (f := fun t => wave n t * star (wave m t)) Y (a := (0 : ℝ)) (b := T)).symm
  rw [hsub]
  have hfac : (fun u : ℝ => wave n (u + Y) * star (wave m (u + Y))) =
      fun u => (wave n Y * star (wave m Y)) * (wave n u * star (wave m u)) := by
    ext u
    rw [wave_add n u Y, wave_add m u Y, star_mul']
    ring
  rw [hfac, intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_star,
    wave_norm, wave_norm, mul_one, one_mul]
  exact wave_cross n m hn hm hne T hT

private lemma term_vert_four_bn (f : ℕ → ℂ) (m : ℕ) (t : ℝ) :
    LSeries.term f (vert 4 t) m = LSeries.term f 4 m * star (wave m t) := by
  by_cases hm : m = 0
  · simp [hm]
  rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm, cpow_vert_four m (by omega)]
  have hinv : (wave m t)⁻¹ = star (wave m t) := by
    have h0 : wave m t ≠ 0 := by unfold wave; exact Complex.exp_ne_zero _
    exact (inv_eq_of_mul_eq_one_right (wave_mul_star_self m t))
  rw [Complex.cpow_ofNat, ← div_div, div_eq_mul_inv _ (wave m t), hinv]

private def momentY (D : ℂ → ℂ) (Y σ : ℝ) (n : ℕ) (T : ℝ) : ℂ :=
  ∫ t in Y..(Y + T), D (vert σ t) * (n : ℂ) ^ (vert σ t)

private theorem recoverY (a : ℕ → ℝ) (D : ℂ → ℂ) (Y : ℝ)
    (hsum : LSeriesSummable (fun n => (a n : ℂ)) 4)
    (heq : ∀ s : ℂ, s.re = 4 → Y ≤ s.im → D s = LSeries (fun n => (a n : ℂ)) s) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 1 ≤ n → ∀ T : ℝ, 0 < T →
      ‖momentY D Y 4 n T - (T : ℂ) * (a n : ℂ)‖ ≤ K * (n : ℝ) ^ 5 := by
  let f : ℕ → ℂ := fun m => (a m : ℂ)
  let b := LSeries.term f 4
  have hb : Summable b := hsum
  let B := ∑' m, ‖b m‖
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨4 * B + 1, by positivity, ?_⟩
  intro n hn T hT
  let F (m : ℕ) (t : ℝ) : ℂ :=
    (n : ℂ) ^ 4 * b m * (wave n t * star (wave m t))
  have hpoint (t : ℝ) (ht : Y ≤ t) :
      (∑' m, F m t) = D (vert 4 t) * (n : ℂ) ^ (vert 4 t) := by
    rw [heq _ (by simp [vert]) (by simpa [vert] using ht),
      cpow_vert_four n hn, LSeries, ← tsum_mul_right]
    apply tsum_congr
    intro m
    rw [term_vert_four_bn]
    change (n : ℂ) ^ 4 * b m * (wave n t * star (wave m t)) =
      b m * star (wave m t) * ((n : ℂ) ^ 4 * wave n t)
    ring
  have hint (m : ℕ) : Integrable (F m) (volume.restrict (Set.Ioc Y (Y + T))) := by
    have hc : Continuous (F m) := by unfold F wave; fun_prop
    exact hc.integrableOn_Ioc
  have hnorm (m : ℕ) (t : ℝ) : ‖F m t‖ = (n : ℝ) ^ 4 * ‖b m‖ := by
    simp only [F, norm_mul, norm_pow, Complex.norm_natCast, norm_star, wave_norm, mul_one]
  have hs : Summable (fun m => ∫ t in Set.Ioc Y (Y + T), ‖F m t‖) := by
    simp_rw [← intervalIntegral.integral_of_le (by linarith : Y ≤ Y + T), hnorm,
      intervalIntegral.integral_const, smul_eq_mul, show Y + T - Y = T by ring]
    exact (hb.norm.mul_left ((n : ℝ) ^ 4)).mul_left T
  have hseries := hasSum_integral_of_summable_integral_norm hint hs
  have hIntEq : (∫ t in Set.Ioc Y (Y + T), ∑' m, F m t) = momentY D Y 4 n T := by
    unfold momentY
    rw [intervalIntegral.integral_of_le (by linarith : Y ≤ Y + T)]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => hpoint t ht.1.le
  rw [hIntEq] at hseries
  simp_rw [← intervalIntegral.integral_of_le (by linarith : Y ≤ Y + T)] at hseries
  have hdiff := hseries.sub (hasSum_ite_eq n ((T : ℂ) * (a n : ℂ)))
  have hmain : ‖momentY D Y 4 n T - (T : ℂ) * (a n : ℂ)‖ ≤ B * (4 * (n : ℝ) ^ 5) := by
    refine hdiff.norm_le_of_bounded (hb.norm.hasSum.mul_right (4 * (n : ℝ) ^ 5)) ?_
    intro m
    by_cases hmn : m = n
    · subst m
      have hbdiag : (n : ℂ) ^ 4 * b n = (a n : ℂ) := by
        have hn0 : n ≠ 0 := by omega
        have hn0' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        change (n : ℂ) ^ 4 * LSeries.term f 4 n = f n
        rw [LSeries.term_of_ne_zero hn0, Complex.cpow_ofNat, mul_div_cancel₀ _ (pow_ne_zero _ hn0')]
      simp only [F, hbdiag, wave_mul_star_self, mul_one, intervalIntegral.integral_const,
        show Y + T - Y = T by ring, Complex.real_smul, ite_true, sub_self, norm_zero]
      positivity
    · rw [ite_eq_right hmn, sub_zero]
      by_cases hm : m = 0
      · subst m
        simp [F, b]
      unfold F
      rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      calc
        _ ≤ (n : ℝ) ^ 4 * ‖b m‖ * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (wave_cross_shift n m hn (by omega) (Ne.symm hmn) Y T hT)
            (by positivity)
        _ = _ := by ring
  refine hmain.trans ?_
  nlinarith [show 0 ≤ (n : ℝ) ^ 5 by positivity]

private theorem shiftY (D : ℂ → ℂ) (Y σ K : ℝ) (hY : 0 ≤ Y) (hσ : 0 < σ) (hs : σ ≤ 4) (hK : 0 < K)
    (hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y ≤ s.im → DifferentiableAt ℂ D s)
    (hbound : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y ≤ s.im → ‖D s‖ ≤ K * height |s.im|)
    (n : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 0 < T) :
    ‖momentY D Y σ n T - momentY D Y 4 n T‖ ≤ 8 * K * height (Y + T) * (n : ℝ) ^ 4 := by
  let f : ℂ → ℂ := fun s => D s * (n : ℂ) ^ s
  let J : ℝ → ℂ := fun t => ∫ x in σ..4, f (vert x t)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hrec : DifferentiableOn ℂ f
      (Set.uIcc (vert σ Y).re (vert 4 (Y + T)).re ×ℂ
       Set.uIcc (vert σ Y).im (vert 4 (Y + T)).im) := by
    intro s h
    rw [Complex.mem_reProdIm] at h
    simp only [vert, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add] at h
    rw [Set.uIcc_of_le hs, Set.uIcc_of_le (by linarith : Y ≤ Y + T)] at h
    exact ((hd s h.1.1 h.1.2 h.2.1).mul
      (differentiableAt_id.const_cpow (Or.inl hn0))).differentiableWithinAt
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (vert σ Y) (vert 4 (Y + T)) hrec
  simp only [vert, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, smul_eq_mul] at he
  change J Y - J (Y + T) + Complex.I * momentY D Y 4 n T - Complex.I * momentY D Y σ n T = 0 at he
  have heq : Complex.I * (momentY D Y σ n T - momentY D Y 4 n T) = J Y - J (Y + T) := by
    linear_combination -he
  have hside (t : ℝ) (ht : Y ≤ t) (ht' : t ≤ Y + T) :
      ‖J t‖ ≤ K * height (Y + T) * (n : ℝ) ^ 4 * 4 := by
    have ht0 : 0 ≤ t := by linarith
    have hht : 0 ≤ height (Y + T) := zero_le_one.trans (height_ge_one (by linarith))
    have hb (x : ℝ) (hx : x ∈ Set.uIoc σ 4) :
        ‖f (vert x t)‖ ≤ K * height (Y + T) * (n : ℝ) ^ 4 := by
      rw [Set.uIoc_of_le hs] at hx
      have h1 := hbound (vert x t) (by simp [vert]; exact hx.1.le) (by simp [vert]; exact hx.2)
        (by simp [vert]; exact ht)
      simp only [vert, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h1
      rw [abs_of_nonneg ht0] at h1
      change ‖D (vert x t) * (n : ℂ) ^ (vert x t)‖ ≤ _
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < n from hn)]
      have hre : (vert x t).re = x := by simp [vert]
      rw [hre]
      refine mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (height_mono ht0 ht') hK.le))
        ?_ (by positivity) (by positivity)
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (show x ≤ (4 : ℕ) by norm_num; exact hx.2)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith)]; linarith) (by positivity))
  calc
    _ = ‖Complex.I * (momentY D Y σ n T - momentY D Y 4 n T)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖J Y - J (Y + T)‖ := by rw [heq]
    _ ≤ ‖J Y‖ + ‖J (Y + T)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith [hside Y le_rfl (by linarith), hside (Y + T) (by linarith) le_rfl]

private def gramEntryY (b : ℕ → ℝ) (n m : ℕ) (t : ℝ) : ℂ :=
  ((b n * b m : ℝ) : ℂ) * (wave n t * star (wave m t))

private theorem gram_expandY (b : ℕ → ℝ) (s : Finset ℕ) (t : ℝ) :
    ((‖∑ n ∈ s, (b n : ℂ) * wave n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, gramEntryY b n m t := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [gramEntryY, Complex.ofReal_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

private theorem gramY (b : ℕ → ℝ) (N : ℕ) (Y T : ℝ) (hT : 0 < T) (hbig : 4 * (N : ℝ) ^ 2 ≤ T) :
    (∫ t in Y..(Y + T), ‖∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * wave n t‖ ^ 2) ≤
      2 * T * ∑ n ∈ Finset.Icc 1 N, (b n) ^ 2 := by
  let S := Finset.Icc 1 N
  have hc (n m : ℕ) : Continuous (gramEntryY b n m) := by
    unfold gramEntryY wave
    fun_prop
  have hs (n : ℕ) : Continuous (fun t => ∑ m ∈ S, gramEntryY b n m t) :=
    continuous_finsetSum _ fun m _ => hc n m
  have hEq : ((∫ t in Y..(Y + T), ‖∑ n ∈ S, (b n : ℂ) * wave n t‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, ∫ t in Y..(Y + T), gramEntryY b n m t := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [gram_expandY]
    rw [intervalIntegral.integral_finsetSum (s := S) (f := fun n t => ∑ m ∈ S, gramEntryY b n m t)
      (fun n _ => (hs n).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact intervalIntegral.integral_finsetSum (s := S) (f := gramEntryY b n)
      (fun m _ => (hc n m).intervalIntegrable _ _)
  have he := congrArg Complex.re hEq
  simp only [Complex.ofReal_re, Complex.re_sum] at he
  have hle (n m : ℕ) (hn : n ∈ S) (hm : m ∈ S) :
      (∫ t in Y..(Y + T), gramEntryY b n m t).re ≤
        (if n = m then T * (b n) ^ 2 else 0) + 2 * (N : ℝ) * ((b n) ^ 2 + (b m) ^ 2) := by
    unfold gramEntryY
    rw [intervalIntegral.integral_const_mul]
    by_cases h : n = m
    · subst m
      simp only [wave_mul_star_self, ↓reduceIte]
      refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
      simp [intervalIntegral.integral_const, Complex.real_smul]
      exact le_of_eq (by ring)
    simp only [h, ↓reduceIte, zero_add]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcross := wave_cross_shift n m (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hm).1 h Y T hT
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    calc
      _ ≤ |b n * b m| * (4 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hcross.trans (by gcongr)) (abs_nonneg _)
      _ = 2 * (N : ℝ) * (2 * |b n * b m|) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [abs_mul]
        nlinarith only [sq_nonneg (|b n| - |b m|), sq_abs (b n), sq_abs (b m)]
  have htot :
      (∑ n ∈ S, ∑ m ∈ S,
        ((if n = m then T * (b n) ^ 2 else 0) + 2 * (N : ℝ) * ((b n) ^ 2 + (b m) ^ 2))) ≤
        2 * T * ∑ n ∈ S, (b n) ^ 2 := by
    have hcard : S.card = N := by simp [S, Nat.card_Icc]
    have hdiag (n : ℕ) (hn : n ∈ S) :
        (∑ m ∈ S, if n = m then T * (b n) ^ 2 else 0) = T * (b n) ^ 2 :=
      Finset.sum_ite_eq_of_mem S n (fun _ => T * (b n) ^ 2) hn
    rw [Finset.sum_congr rfl (fun n (hn : n ∈ S) => by
      rw [Finset.sum_add_distrib, hdiag n hn, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul, hcard])]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard]
    have hnonneg : 0 ≤ ∑ n ∈ S, (b n) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right hbig hnonneg]
  exact he.le.trans ((Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hle n m hn hm).trans htot)

private def probeY (b : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (b n : ℂ) * wave n t

private lemma meanY (a : ℕ → ℝ) (N : ℕ) (D : ℂ → ℂ) (Y σ T M : ℝ)
    (hN : 1 ≤ N) (hs : 0 < σ) (ht : T = (N : ℝ) ^ 6)
    (hbig : 4 * (N : ℝ) ^ 2 ≤ T)
    (hc : ContinuousOn (fun t => D (vert σ t)) (Set.Icc Y (Y + T)))
    (hb : ∀ t ∈ Set.Icc Y (Y + T), ‖D (vert σ t)‖ ≤ M)
    (herr : ∀ n ∈ Finset.Icc 1 N, ‖momentY D Y σ n T - (T : ℂ) * (a n : ℂ)‖ ≤ M * (N : ℝ) ^ 5) :
    (∑ n ∈ Finset.Icc 1 N, (a n) ^ 2) ≤ 6 * ((N : ℝ) ^ σ) ^ 2 * M ^ 2 := by
  have hT : 0 < T := by rw [ht]; positivity
  have hleY : Y ≤ Y + T := by linarith
  have hcontP (b : ℕ → ℝ) : Continuous (probeY b N) := by
    unfold probeY wave
    fun_prop
  let b := fun n : ℕ => a n * (n : ℝ) ^ σ
  let X := ((N : ℝ) ^ σ) ^ 2
  have hx : 0 < X := by unfold X; positivity
  have hpair :
      (∫ t in Y..(Y + T), (D (vert σ t) * probeY b N t).re) =
        ∑ n ∈ Finset.Icc 1 N, a n * (momentY D Y σ n T).re := by
    have hDint : ContinuousOn (fun t => D (vert σ t) * probeY b N t) (Set.Icc Y (Y + T)) :=
      hc.mul (hcontP b).continuousOn
    have hi : IntervalIntegrable (fun t => D (vert σ t) * probeY b N t) volume Y (Y + T) :=
      hDint.intervalIntegrable_of_Icc hleY
    have h : (∫ t in Y..(Y + T), D (vert σ t) * probeY b N t) =
        ∑ n ∈ Finset.Icc 1 N, (a n : ℂ) * momentY D Y σ n T := by
      simp only [probeY, Finset.mul_sum]
      rw [intervalIntegral.integral_finsetSum (f := fun n t =>
        D (vert σ t) * ((b n : ℂ) * wave n t)) (by
          intro n _
          have hc1 : ContinuousOn (fun t => D (vert σ t) * ((b n : ℂ) * wave n t))
              (Set.Icc Y (Y + T)) :=
            hc.mul (continuous_const.mul (by unfold wave; fun_prop)).continuousOn
          exact hc1.intervalIntegrable_of_Icc hleY)]
      apply Finset.sum_congr rfl
      intro n hn
      rw [momentY, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [cpow_vert_at n (Finset.mem_Icc.mp hn).1, b, Complex.ofReal_mul]
      ring
    calc
      _ = (∫ t in Y..(Y + T), D (vert σ t) * probeY b N t).re :=
        intervalIntegral.intervalIntegral_re hi
      _ = _ := by rw [h, Complex.re_sum]; simp
  have hup : (∑ n ∈ Finset.Icc 1 N, a n * (momentY D Y σ n T).re) ≤
      2 * T * X * M ^ 2 + (T / 4) * ∑ n ∈ Finset.Icc 1 N, (a n) ^ 2 := by
    have hsum : (∑ n ∈ Finset.Icc 1 N, (b n) ^ 2) ≤
        X * ∑ n ∈ Finset.Icc 1 N, (a n) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      unfold b X
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
          hs.le) 2) (sq_nonneg _)
    have henergy : (∫ t in Y..(Y + T), ‖probeY b N t‖ ^ 2) ≤
        2 * T * (X * ∑ n ∈ Finset.Icc 1 N, (a n) ^ 2) :=
      (gramY b N Y T hT hbig).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    have h1 : ContinuousOn (fun t : ℝ => (D (vert σ t) * probeY b N t).re) (Set.Icc Y (Y + T)) :=
      Complex.continuous_re.continuousOn.comp (hc.mul (hcontP b).continuousOn) (Set.mapsTo_univ _ _)
    have h2 : Continuous (fun t : ℝ => ‖probeY b N t‖ ^ 2) := (hcontP b).norm.pow 2
    have hu : (∫ t in Y..(Y + T), (8 * X) * (D (vert σ t) * probeY b N t).re) ≤
        ∫ t in Y..(Y + T), 16 * X ^ 2 * M ^ 2 + ‖probeY b N t‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on hleY
        ((continuousOn_const.mul h1).intervalIntegrable_of_Icc hleY)
        ((continuous_const.add h2).intervalIntegrable _ _) ?_
      intro t h
      have hz : (D (vert σ t) * probeY b N t).re ≤ M * ‖probeY b N t‖ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hb t h) (norm_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hz hx.le, sq_nonneg (4 * X * M - ‖probeY b N t‖)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const (h2.intervalIntegrable _ _), intervalIntegral.integral_const,
        show Y + T - Y = T by ring, smul_eq_mul] at hu
    rw [← hpair]
    apply le_of_mul_le_mul_left _ (show 0 < 8 * X by positivity)
    linarith only [hu, henergy]
  have hlow : (3 * T ^ 2 / 4) * (∑ n ∈ Finset.Icc 1 N, (a n) ^ 2) ≤
      T * (∑ n ∈ Finset.Icc 1 N, a n * (momentY D Y σ n T).re) + T ^ 2 * M ^ 2 := by
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        (3 * T ^ 2 / 4) * (a n) ^ 2 ≤
          T * (a n * (momentY D Y σ n T).re) + (M * (N : ℝ) ^ 5) ^ 2 := by
      have hab := (Complex.abs_re_le_norm _).trans (herr n hn)
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hab
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
      rw [sq_abs] at hsq
      linarith only [hsq, sq_nonneg ((momentY D Y σ n T).re - T * a n / 2)]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] at hsum
    refine hsum.trans (add_le_add_right ?_ _)
    have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    rw [ht]
    calc
      _ = (N : ℝ) ^ 11 * M ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 12 * M ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by decide)) (sq_nonneg _)
      _ = _ := by ring
  have h1 : 1 ≤ X := by
    unfold X
    exact one_le_pow₀ (Real.one_le_rpow (by exact_mod_cast hN) hs.le)
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  have hupT := mul_le_mul_of_nonneg_left hup hT.le
  apply le_of_mul_le_mul_left _ (show 0 < T ^ 2 / 2 by positivity)
  nlinarith only [hlow, hupT, mul_le_mul_of_nonneg_right h1 (mul_nonneg hT2.le hM2)]

private lemma height_shift_power (x Y ε : ℝ) (hx : 1 ≤ x) (hY : 0 ≤ Y) (he : 0 < ε) :
    height (Y + x ^ 6) ≤ (2 + Y + 6 / ε) * x ^ ε := by
  have hp : 0 < x := by linarith
  have one : 1 ≤ x ^ 6 := one_le_pow₀ hx
  have hlog : Real.log (1 + (Y + x ^ 6)) ≤ Real.log ((2 + Y) * x ^ 6) :=
    Real.log_le_log (by positivity) (by nlinarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 + Y)
  have hle := Real.log_le_rpow_div hp.le he
  have hxp := Real.one_le_rpow hx he.le
  unfold height
  rw [add_mul, add_mul, div_mul_eq_mul_div, mul_div_assoc]
  push_cast at hlog
  nlinarith only [h2, hle, hxp, hlog, hY]

private theorem tv_power_bound (P : ℕ → Bool) (D : ℂ → ℂ) (Y σ K ε : ℝ)
    (hY : 0 ≤ Y) (hs : 0 < σ) (hs4 : σ ≤ 4) (hK : 0 < K) (hε : 0 < ε)
    (hd : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y ≤ s.im → DifferentiableAt ℂ D s)
    (hbound : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y ≤ s.im → ‖D s‖ ≤ K * height |s.im|)
    (hsum : LSeriesSummable (fun n => (delta P n : ℂ)) 4)
    (heq : ∀ s : ℂ, s.re = 4 → Y ≤ s.im → D s = LSeries (fun n => (delta P n : ℂ)) s) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      (∑ n ∈ Finset.Icc 1 N, |delta P n|) ≤ B * (N : ℝ) ^ (2 * σ + ε) := by
  obtain ⟨R, hR, hrec⟩ := recoverY (delta P) D Y hsum heq
  let A := 8 * K + R
  have hA : 0 < A := by unfold A; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C1 := 2 + Y + 6 / (ε / 2)
  have hC1 : 0 < C1 := by unfold C1; positivity
  refine ⟨(6 * A ^ 2 * C1 ^ 2) / Real.log 2, by positivity, ?_⟩
  intro N hN
  let T := (N : ℝ) ^ 6
  let M := A * height (Y + T)
  have ht : 0 < T := by unfold T; positivity
  have hYT : 0 ≤ Y + T := by linarith
  have hL := height_ge_one hYT
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hbig : 4 * (N : ℝ) ^ 2 ≤ T := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h4 : 4 ≤ (N : ℝ) ^ 4 := by
      have : 4 ≤ (N : ℝ) ^ 2 := by nlinarith
      exact this.trans (pow_le_pow_right₀ hn1 (by decide))
    calc
      4 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 4 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = T := by unfold T; ring
  have hc : ContinuousOn (fun t => D (vert σ t)) (Set.Icc Y (Y + T)) := by
    intro t htI
    have h := hd (vert σ t) (by simp [vert]) (by simp [vert]; exact hs4)
      (by simp [vert]; exact htI.1)
    exact (h.continuousAt.comp (f := vert σ) (by unfold vert; fun_prop)).continuousWithinAt
  have hb (t : ℝ) (h : t ∈ Set.Icc Y (Y + T)) : ‖D (vert σ t)‖ ≤ M := by
    have hh := hbound (vert σ t) (by simp [vert]) (by simp [vert]; exact hs4)
      (by simp [vert]; exact h.1)
    have ht0 : 0 ≤ t := by linarith [h.1]
    simp only [vert, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at hh
    rw [abs_of_nonneg ht0] at hh
    exact hh.trans (mul_le_mul (by unfold A; linarith) (height_mono ht0 h.2)
      (zero_le_one.trans (height_ge_one ht0)) hA.le)
  have herr (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      ‖momentY D Y σ n T - (T : ℂ) * (delta P n : ℂ)‖ ≤ M * (N : ℝ) ^ 5 := by
    obtain ⟨hn, hnN⟩ := Finset.mem_Icc.mp hn
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have h4 : (n : ℝ) ^ 4 ≤ (N : ℝ) ^ 5 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 4).trans (pow_le_pow_right₀ hn1 (by decide))
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg n) hn' 5
    calc
      _ ≤ ‖momentY D Y σ n T - momentY D Y 4 n T‖ +
          ‖momentY D Y 4 n T - (T : ℂ) * (delta P n : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 8 * K * height (Y + T) * (n : ℝ) ^ 4 + R * (n : ℝ) ^ 5 := by
        have hr := hrec n hn T ht
        linarith only [shiftY D Y σ K hY hs hs4 hK hd hbound n hn T ht, hr]
      _ ≤ 8 * K * height (Y + T) * (N : ℝ) ^ 5 + R * height (Y + T) * (N : ℝ) ^ 5 := by
        have h1 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8 * K * height (Y + T))
        have h2 := mul_le_mul (le_mul_of_one_le_right hR.le hL) h5 (by positivity) (by positivity)
        linarith only [h1, h2]
      _ = _ := by unfold M A; ring
  have hsq := meanY (delta P) N D Y σ T M (by omega) hs rfl hbig hc hb herr
  have hht := height_shift_power (N : ℝ) Y (ε / 2) hn1 hY (by linarith)
  have habsorb : 6 * ((N : ℝ) ^ σ) ^ 2 * M ^ 2 ≤
      (6 * A ^ 2 * C1 ^ 2) * (N : ℝ) ^ (2 * σ + ε) := by
    have hp : (0 : ℝ) < N := by positivity
    have hid : ((N : ℝ) ^ σ) ^ 2 * ((N : ℝ) ^ (ε / 2)) ^ 2 = (N : ℝ) ^ (2 * σ + ε) := by
      rw [← mul_pow, ← Real.rpow_add hp, sq, ← Real.rpow_add hp]
      congr 1
      ring
    have hht0 : 0 ≤ height (Y + T) := zero_le_one.trans hL
    calc
      6 * ((N : ℝ) ^ σ) ^ 2 * M ^ 2
        = 6 * ((N : ℝ) ^ σ) ^ 2 * (A ^ 2 * height (Y + T) ^ 2) := by unfold M; ring
      _ ≤ 6 * ((N : ℝ) ^ σ) ^ 2 * (A ^ 2 * (C1 * (N : ℝ) ^ (ε / 2)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hht0 hht 2) (sq_nonneg A)) (by positivity)
      _ = (6 * A ^ 2 * C1 ^ 2) * (((N : ℝ) ^ σ) ^ 2 * ((N : ℝ) ^ (ε / 2)) ^ 2) := by ring
      _ = _ := by rw [hid]
  rw [div_mul_eq_mul_div, le_div_iff₀ hl, mul_comm _ (Real.log 2)]
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, Real.log 2 * |delta P n| := Finset.mul_sum ..
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (delta P n) ^ 2 := Finset.sum_le_sum fun n _ => gapBI P n
    _ ≤ _ := hsq.trans habsorb

private lemma mul_deriv_pow_mul {s0 : ℂ} (n : ℕ) (w : ℂ → ℂ) (z : ℂ)
    (hw : DifferentiableAt ℂ w z) :
    (z - s0) * deriv (fun x => (x - s0) ^ n * w x) z =
      (n : ℂ) * (z - s0) ^ n * w z + (z - s0) ^ (n + 1) * deriv w z := by
  have hd : HasDerivAt (fun x => (x - s0) ^ n * w x)
      (((n : ℂ) * (z - s0) ^ (n - 1) * 1) * w z + (z - s0) ^ n * deriv w z) z :=
    (((hasDerivAt_id z).sub_const s0).pow n).mul hw.hasDerivAt
  rw [hd.deriv]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

private theorem order_eq_of_identity {F Z L : ℂ → ℂ} {s0 : ℂ}
    (hF : AnalyticAt ℂ F s0) (hZ : AnalyticAt ℂ Z s0) (hL : AnalyticAt ℂ L s0)
    (hFnt : analyticOrderAt F s0 ≠ ⊤) (hZnt : analyticOrderAt Z s0 ≠ ⊤)
    (hId : ∀ᶠ z in 𝓝 s0, L z * F z * Z z = F z * deriv Z z - deriv F z * Z z) :
    analyticOrderAt F s0 = analyticOrderAt Z s0 := by
  set a := (analyticOrderAt F s0).toNat
  set b := (analyticOrderAt Z s0).toNat
  have ha_eq : analyticOrderAt F s0 = (a : ENat) := (ENat.natCast_toNat hFnt).symm
  have hb_eq : analyticOrderAt Z s0 = (b : ENat) := (ENat.natCast_toNat hZnt).symm
  obtain ⟨u, hu, hunz, hu'⟩ := hF.analyticOrderAt_eq_natCast.mp ha_eq
  obtain ⟨v, hv, hvnz, hv'⟩ := hZ.analyticOrderAt_eq_natCast.mp hb_eq
  have hev : ∀ᶠ z in 𝓝[≠] s0,
      (z - s0) * L z * u z * v z =
        ((b : ℂ) - (a : ℂ)) * u z * v z + (z - s0) * (u z * deriv v z - deriv u z * v z) := by
    have hnhds : ∀ᶠ z in 𝓝 s0,
        (L z * F z * Z z = F z * deriv Z z - deriv F z * Z z) ∧
        (F =ᶠ[𝓝 z] fun x => (x - s0) ^ a * u x) ∧
        (Z =ᶠ[𝓝 z] fun x => (x - s0) ^ b * v x) ∧
        DifferentiableAt ℂ u z ∧ DifferentiableAt ℂ v z := by
      filter_upwards [hId, hu'.eventually_nhds, hv'.eventually_nhds,
        hu.eventually_analyticAt, hv.eventually_analyticAt] with z hz hFz hZz huz hvz
      exact ⟨hz, hFz.mono fun _ h => by simpa [smul_eq_mul] using h,
        hZz.mono fun _ h => by simpa [smul_eq_mul] using h,
        huz.differentiableAt, hvz.differentiableAt⟩
    filter_upwards [self_mem_nhdsWithin, hnhds.filter_mono nhdsWithin_le_nhds] with z hzne hz
    obtain ⟨hEq, hFz, hZz, huz, hvz⟩ := hz
    have hFval : F z = (z - s0) ^ a * u z := hFz.self_of_nhds
    have hZval : Z z = (z - s0) ^ b * v z := hZz.self_of_nhds
    have hdF : deriv F z = deriv (fun x => (x - s0) ^ a * u x) z := hFz.deriv_eq
    have hdZ : deriv Z z = deriv (fun x => (x - s0) ^ b * v x) z := hZz.deriv_eq
    have hmul : (z - s0) * (L z * F z * Z z) =
        (z - s0) * (F z * deriv Z z - deriv F z * Z z) := congrArg ((z - s0) * ·) hEq
    have hLHS : (z - s0) * (L z * F z * Z z) =
        (z - s0) ^ (a + b) * ((z - s0) * L z * u z * v z) := by
      rw [hFval, hZval, pow_add]
      ring
    have hRHS : (z - s0) * (F z * deriv Z z - deriv F z * Z z) =
        (z - s0) ^ (a + b) *
          (((b : ℂ) - (a : ℂ)) * u z * v z + (z - s0) * (u z * deriv v z - deriv u z * v z)) := by
      rw [mul_sub, ← mul_assoc, mul_comm (z - s0) (F z), mul_assoc, hdZ, mul_deriv_pow_mul b v z hvz,
        ← mul_assoc, hdF, mul_deriv_pow_mul a u z huz, hFval, hZval, pow_add, pow_succ, pow_succ]
      ring
    rw [hLHS, hRHS] at hmul
    exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hzne)) hmul
  have hT1 : Tendsto (fun z => (z - s0) * L z * u z * v z) (𝓝[≠] s0) (𝓝 0) := by
    have hc : ContinuousAt (fun z => (z - s0) * L z * u z * v z) s0 :=
      (((continuousAt_id.sub continuousAt_const).mul hL.continuousAt).mul hu.continuousAt).mul
        hv.continuousAt
    simpa using hc.continuousWithinAt.tendsto
  have hT2 : Tendsto (fun z => ((b : ℂ) - (a : ℂ)) * u z * v z +
        (z - s0) * (u z * deriv v z - deriv u z * v z)) (𝓝[≠] s0)
      (𝓝 (((b : ℂ) - (a : ℂ)) * u s0 * v s0)) := by
    have hc : ContinuousAt (fun z => ((b : ℂ) - (a : ℂ)) * u z * v z +
        (z - s0) * (u z * deriv v z - deriv u z * v z)) s0 :=
      ((continuousAt_const.mul hu.continuousAt).mul hv.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul
          ((hu.continuousAt.mul hv.deriv.continuousAt).sub
            (hu.deriv.continuousAt.mul hv.continuousAt)))
    simpa using hc.continuousWithinAt.tendsto
  have h0 : (0 : ℂ) = ((b : ℂ) - (a : ℂ)) * u s0 * v s0 :=
    tendsto_nhds_unique hT1 (hT2.congr' (hev.mono fun _ h => h.symm))
  have hba : (b : ℂ) - (a : ℂ) = 0 := by
    have h1 : ((b : ℂ) - (a : ℂ)) * (u s0 * v s0) = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hunz hvnz)
  have hab : a = b := by
    have : (a : ℂ) = (b : ℂ) := by linear_combination -hba
    exact Nat.cast_injective this
  rw [ha_eq, hb_eq, hab]

end VariationBN04

open VariationBI VariationBN04 MeasureTheory Filter Topology Set

theorem Conjectures.TriangleLogSaving.Bn04 : (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C →
  {s : ℂ | θ < s.re ∧ ¬ eqOrd P s}.Finite →
  ∀ s : ℂ, 2*θ < s.re → eqOrd P s) := by
  intro d A J F Z regular eqOrd P θ C hθ' hreg hFin s0 hs0
  obtain ⟨hθ, hC, hA, hF⟩ := hreg
  let Efin : Finset ℂ := hFin.toFinset
  let Y0 : ℝ := (∑ w ∈ Efin, |w.im|) + 1
  have hOrd : ∀ s : ℂ, θ < s.re → Y0 < s.im →
      analyticOrderAt (reg P) s = analyticOrderAt zreg s := by
    intro s hsre hsim
    by_contra hne
    have hmem : s ∈ Efin := hFin.mem_toFinset.mpr ⟨hsre, hne⟩
    have hle : |s.im| ≤ ∑ w ∈ Efin, |w.im| :=
      Finset.single_le_sum (fun w _ => abs_nonneg w.im) hmem
    linarith [le_abs_self s.im]
  let σ : ℝ := min ((θ + 1 / 4) / 2) ((θ + s0.re / 2) / 2)
  have hσ_gt : θ < σ := by
    unfold σ
    exact lt_min (by linarith) (by linarith)
  have hσ_lt : σ < 1 / 4 := (min_le_left _ _).trans_lt (by linarith)
  have h2σ_lt : 2 * σ < s0.re := by
    have : σ ≤ (θ + s0.re / 2) / 2 := min_le_right _ _
    linarith
  obtain ⟨H, K, Y1, hK, hY1_nonneg, hY1_gt, hH, hHbound, hLarge⟩ :=
    upperGrowthBN04 P θ C σ Y0 hθ hθ' hC hA hF hOrd hσ_gt hσ_lt
  obtain ⟨hsum4, hseries⟩ := upperSeriesBN04 P θ C Y0 hθ hθ' hC hA H hH
  let D : ℂ → ℂ := fun s => -(deriv H s / H s)
  have hdD : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y1 ≤ s.im → DifferentiableAt ℂ D s := by
    intro s hs1 _ hsim
    obtain ⟨ha, hn, _⟩ := hH s (hσ_gt.trans_le hs1) (hY1_gt.trans_le hsim)
    exact (ha.deriv.differentiableAt.div ha.differentiableAt hn).neg
  have hbD : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → Y1 ≤ s.im → ‖D s‖ ≤ K * height |s.im| := by
    intro s hs1 hs2 hsim
    rw [show D s = -(deriv H s / H s) from rfl, norm_neg]
    exact hHbound s hs1 hs2 hsim
  have heqD : ∀ s : ℂ, s.re = 4 → Y1 ≤ s.im → D s = LSeries (fun n => (delta P n : ℂ)) s := by
    intro s hs4 hsim
    exact hseries s (by linarith) (hY1_gt.trans_le hsim)
  let ε : ℝ := (s0.re - 2 * σ) / 2
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨B, hB, hTV⟩ := tv_power_bound P D Y1 σ K ε hY1_nonneg (hθ.trans hσ_gt)
    (by linarith) hK hε hdD hbD hsum4 heqD
  let α : ℝ := 2 * σ + ε
  have hα_nonneg : 0 ≤ α := by unfold α; linarith
  have hα_gt_θ : θ < α := by unfold α; linarith
  have hα_lt_s0 : α < s0.re := by unfold α ε; linarith
  let f : ℕ → ℂ := fun n => (delta P n : ℂ)
  have hBigO : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖f n‖) =O[atTop] (fun N : ℕ => (N : ℝ) ^ α) := by
    refine Asymptotics.isBigO_iff.mpr ⟨B, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hnorm_eq : (∑ n ∈ Finset.Icc 1 N, ‖f n‖) = ∑ n ∈ Finset.Icc 1 N, |delta P n| := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [f]
    rw [hnorm_eq, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) α)]
    exact hTV N hN
  let W : Set ℂ := {s : ℂ | α < s.re}
  have hW_open : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hW_conv : Convex ℝ W := convex_halfSpace_gt (Complex.reCLM.isLinear) α
  have hL_an : AnalyticOnNhd ℂ (LSeries f) W := by
    apply DifferentiableOn.analyticOnNhd _ hW_open
    intro s hs
    change α < s.re at hs
    let r : ℝ := (α + s.re) / 2
    have hsr : LSeriesSummable f (r : ℂ) :=
      LSeriesSummable_of_sum_norm_bigO hBigO hα_nonneg (by simp [r]; linarith)
    have hlt : LSeries.abscissaOfAbsConv f < (s.re : EReal) :=
      hsr.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by simp [r]; linarith))
    exact (LSeries_hasDerivAt hlt).differentiableAt.differentiableWithinAt
  have hF_W : AnalyticOnNhd ℂ (reg P) W := fun s hs => (hF s (hα_gt_θ.trans hs)).2.1
  have hZ_W : AnalyticOnNhd ℂ zreg W := fun s hs => (hF s (hα_gt_θ.trans hs)).2.2
  let LHS : ℂ → ℂ := fun s => LSeries f s * reg P s * zreg s
  let RHS : ℂ → ℂ := fun s => reg P s * deriv zreg s - deriv (reg P) s * zreg s
  have hLHS_an : AnalyticOnNhd ℂ LHS W := (hL_an.mul hF_W).mul hZ_W
  have hF'_W : AnalyticOnNhd ℂ (deriv (reg P)) W := fun s hs => (hF_W s hs).deriv
  have hZ'_W : AnalyticOnNhd ℂ (deriv zreg) W := fun s hs => (hZ_W s hs).deriv
  have hRHS_an : AnalyticOnNhd ℂ RHS W :=
    (hF_W.mul hZ'_W).sub (hF'_W.mul hZ_W)
  let z0 : ℂ := ⟨max 4 (α + 1), Y0 + 1⟩
  have hz0_W : z0 ∈ W := by
    change α < z0.re
    exact lt_of_lt_of_le (by linarith) (le_max_right 4 (α + 1))
  have hEv : LHS =ᶠ[𝓝 z0] RHS := by
    have hopen : IsOpen ({s : ℂ | 3 < s.re} ∩ {s : ℂ | Y0 < s.im}) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt continuous_const Complex.continuous_im)
    have hz0_in : z0 ∈ ({s : ℂ | 3 < s.re} ∩ {s : ℂ | Y0 < s.im}) :=
      ⟨lt_of_lt_of_le (by norm_num : (3 : ℝ) < 4) (le_max_left 4 (α + 1)), by simp [z0]⟩
    filter_upwards [hopen.mem_nhds hz0_in] with s hs
    have hs3 : 3 < s.re := hs.1
    have hsim : Y0 < s.im := hs.2
    obtain ⟨hHa, hHn, hHeq⟩ := hH s (by linarith) hsim
    have hZa : AnalyticAt ℂ zreg s := (hF s (by linarith)).2.2
    have hEvReg : reg P =ᶠ[𝓝 s] fun t => H t * zreg t := by
      filter_upwards [hopen.mem_nhds hs] with t ht
      have ht3 : 3 < t.re := ht.1
      have htim : Y0 < t.im := ht.2
      exact (hH t (by linarith) htim).2.2
    have hdReg : deriv (reg P) s = deriv H s * zreg s + H s * deriv zreg s := by
      rw [hEvReg.deriv_eq, deriv_fun_mul hHa.differentiableAt hZa.differentiableAt]
    have hLs : -(deriv H s / H s) = LSeries f s := hseries s hs3 hsim
    change LSeries f s * reg P s * zreg s = reg P s * deriv zreg s - deriv (reg P) s * zreg s
    rw [← hLs, hHeq, hdReg]
    field_simp
    ring
  have hEqW : Set.EqOn LHS RHS W :=
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hW_conv.isPreconnected hz0_W hEv
  have hId_s0 : ∀ᶠ z in 𝓝 s0, LHS z = RHS z := by
    filter_upwards [hW_open.mem_nhds hα_lt_s0] with z hz
    exact hEqW hz
  obtain ⟨r0, hr0_large, hr0_gt⟩ := (hLarge.and (eventually_gt_atTop α)).exists
  have hr0_W : (r0 : ℂ) ∈ W := by simpa [W] using hr0_gt
  have hW_conn : IsConnected W := ⟨⟨s0, hα_lt_s0⟩, hW_conv.isPreconnected⟩
  have hFnt : analyticOrderAt (reg P) s0 ≠ ⊤ := by
    have h1 := (hF_W.exists_analyticOrderAt_ne_top_iff_forall hW_conn).mp
      ⟨⟨(r0 : ℂ), hr0_W⟩, by
        change analyticOrderAt (reg P) (r0 : ℂ) ≠ ⊤
        have hnz : reg P (r0 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [(hr0_large (r0 : ℂ) (by simp)).1])
        rw [(hF_W _ hr0_W).analyticOrderAt_eq_zero.mpr hnz]; simp⟩
    exact h1 ⟨s0, hα_lt_s0⟩
  have hZnt : analyticOrderAt zreg s0 ≠ ⊤ := by
    have h1 := (hZ_W.exists_analyticOrderAt_ne_top_iff_forall hW_conn).mp
      ⟨⟨(r0 : ℂ), hr0_W⟩, by
        change analyticOrderAt zreg (r0 : ℂ) ≠ ⊤
        have hnz : zreg (r0 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [(hr0_large (r0 : ℂ) (by simp)).2])
        rw [(hZ_W _ hr0_W).analyticOrderAt_eq_zero.mpr hnz]; simp⟩
    exact h1 ⟨s0, hα_lt_s0⟩
  exact order_eq_of_identity (hF_W s0 hα_lt_s0) (hZ_W s0 hα_lt_s0) (hL_an s0 hα_lt_s0)
    hFnt hZnt hId_s0
