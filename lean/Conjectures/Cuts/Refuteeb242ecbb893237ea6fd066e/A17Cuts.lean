import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Event
import Conjectures.Cuts.Refuteeb242ecbb893237ea6fd066e.A17Sums

section SourceLo
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

namespace CutLow

lemma central_dist {K : ℕ} {ε : ℝ} (p : ParamBounds K ε) (c : ℝ) {r : ℤ}
    (hr : central K ε r) :
    |a K c r - c| ≤ 100 * R K ε / (M K ε : ℝ) := by
  have hh : 0 < h K := by linarith only [p.h_ge]
  have hR : 0 < R K ε := by linarith only [p.R_ge]
  have hm : 0 < (M K ε : ℝ) := by exact_mod_cast p.M_pos
  unfold a
  rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hh]
  calc
    _ ≤ (R K ε * (P K : ℝ) / M K ε) * Real.pi / h K := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr Real.pi_pos.le) hh.le
    _ ≤ (R K ε * (22 * h K) / M K ε) * 4 / h K := by
      have hp := p.P_hi
      have hpi := Real.pi_lt_four.le
      gcongr
    _ = 88 * R K ε / (M K ε : ℝ) := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

lemma weight_eq (K : ℕ) (s : Finset ℕ) (b : ℝ) (w : ℂ) (y : X K) :
    Phase.series K s (Phase.weight K b w) y =
      positiveSum K s y ((b:ℂ) + w / (h K:ℂ)) := by
  simp only [Phase.series, Phase.term, Phase.unitPhase, Phase.weight, Phase.expo,
    positiveSum, mul_div_assoc]

lemma analytic (K : ℕ) (s : Finset ℕ) (b c ω : ℝ) (y : X K) (w : ℂ) :
    AnalyticAt ℂ (fun v => Phase.series K s (Phase.residual K b c ω v) y) w := by
  refine Differentiable.analyticAt ?_ w
  unfold Phase.series Phase.term Phase.residual Phase.weight Phase.expo
  fun_prop

lemma band_bad {K : ℕ} {ε b c ω : ℝ} {s : Finset ℕ}
    (hh : 0 < h K) (hR : 0 < R K ε) (hB : 0 ≤ B K ε)
    (hω : 0 ≤ ω) (hω' : ω ≤ freq K ε)
    (hs : s ⊆ Icc 1 K) (hs' : ∀ n ∈ s, ω ≤ Real.log n ∧ Real.log n ≤ ω + B K ε)
    (hmass : (∑ n ∈ s, 1 / (n:ℝ)) ≤ 2 * B K ε)
    (hbudget : B K ε * ((|b-c| + 7 / h K) * B K ε + 7 * freq K ε / h K)^2 ≤ 1)
    (hrate : 10000 * (2 * Real.exp 14) / (R K ε)^2 ≤ noiseRate K / 5) :
    ∃ E : Set (Ω K), MeasurableSet E ∧ (law K).real E ≤ noiseRate K / 5 ∧
      ∀ y ∉ E, ∀ w : ℂ, ‖w‖ ≤ 6 →
        ‖Phase.series K s (Phase.residual K b c ω w) y.2‖ ≤ R K ε := by
  have hmoment (w : ℂ) (hw : ‖w‖ ≤ 7) :
      (∫ y, ‖Phase.series K s (Phase.residual K b c ω w) y.2‖^2 ∂law K) ≤
        2 * Real.exp 14 := by
    refine (Phase.band_law hs hh b c hs' hw).trans ?_
    calc
      _ ≤ Real.exp 14 * ((|b-c| + 7/h K) * B K ε + 7 * freq K ε/h K)^2 *
          (2 * B K ε) := by
        have hf := hω.trans hω'
        gcongr
      _ = 2 * Real.exp 14 *
          (B K ε * ((|b-c| + 7/h K) * B K ε + 7 * freq K ε/h K)^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hbudget
  obtain ⟨E, hm, hE, hg⟩ := exists_disk_bad (law K)
    (fun y w => Phase.series K s (Phase.residual K b c ω w) y.2)
    (fun _ _ => Phase.law_meas _ _ _) (fun y w _ => analytic K s b c ω y.2 w)
    (fun _ _ => Phase.law_sq_int _ _ _) hmoment hR
  exact ⟨E, hm, hE.trans hrate, hg⟩

end CutLow

theorem lowGoal_eventually {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∀ᶠ K in atTop, ∀ j r, central K ε r → LowGoal K ε j r := by
  filter_upwards [eventually_params he he', band_harmonics_eventually he he',
    band_budget_eventually he he',
    noise_budget_eventually he (show 0 < 2 * Real.exp 14 by positivity)]
    with K p hmass hb hrate
  intro j r hr
  have hh : 0 < h K := by linarith only [p.h_ge]
  have hR : 0 < R K ε := by linarith only [p.R_ge]
  have hB : 0 ≤ B K ε := by unfold B; positivity
  have hf : 0 ≤ freq K ε := by
    have hd : 0 ≤ delta K := by linarith only [p.delta_lo]
    unfold freq
    positivity
  have hd := CutLow.central_dist p (center K j) hr
  have hbudget := hb _ (abs_nonneg _) hd
  obtain ⟨_, hlow, hside⟩ := hmass
  have hlo : ∀ n ∈ low K ε, 0 ≤ Real.log n ∧ Real.log n ≤ 0 + B K ε := by
    intro n hn
    obtain ⟨hn',hn''⟩ := mem_filter.mp hn
    exact ⟨(Phase.log_range hn').1, by simpa only [zero_add] using hn''⟩
  have hsi : ∀ n ∈ side K ε,
      freq K ε ≤ Real.log n ∧ Real.log n ≤ freq K ε + B K ε := by
    intro n hn
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hn
    exact ⟨h1.le, by linarith only [hB,h2]⟩
  obtain ⟨E, hEm, hE, hEg⟩ := CutLow.band_bad (s := low K ε) hh hR hB le_rfl hf
    (filter_subset _ _) hlo (by linarith only [hB,hlow.2]) hbudget hrate
  obtain ⟨F, hFm, hF, hFg⟩ := CutLow.band_bad (s := side K ε) hh hR hB hf le_rfl
    (filter_subset _ _) hsi (by linarith only [hB,hside.2]) hbudget hrate
  refine ⟨E ∪ F, hEm.union hFm, ?_, ?_⟩
  · linarith only [hE, hF, measureReal_union_le (μ := law K) E F]
  intro y hy w hw
  have hl := hEg y (fun h => hy (Or.inl h)) w hw
  have hs := hFg y (fun h => hy (Or.inr h)) w hw
  rw [Phase.low_eq, CutLow.weight_eq] at hl
  rw [Phase.residual_eq, CutLow.weight_eq, Phase.phase_grid hh, mul_comm (_ : ℂ)⁻¹,
    ← div_eq_mul_inv] at hs
  dsimp only [loc, bandValue]
  rw [add_sub_add_comm, two_mul]
  exact (norm_add_le _ _).trans (add_le_add hl hs)

end V17
end
end SourceLo

section SourceHi
noncomputable section
open MeasureTheory Finset Filter
open scoped Classical
namespace V17

private lemma high_series_eq (K : ℕ) (s : Finset ℕ) (x : X K) (b : ℝ) (w : ℂ) :
    positiveSum K s x ((b : ℂ) + w / (h K : ℂ)) =
      Phase.series K s (Phase.weight K b w) x := by
  simp only [positiveSum, Phase.series, Phase.term, Phase.unitPhase, Phase.weight,
    Phase.expo, mul_div_assoc]

private lemma high_analytic (K : ℕ) (s : Finset ℕ) (x : X K) (b : ℝ) (w : ℂ) :
    AnalyticAt ℂ (fun u : ℂ => positiveSum K s x ((b : ℂ) + u / (h K : ℂ))) w := by
  unfold positiveSum
  apply Finset.analyticAt_fun_sum
  intro n _
  have hz : AnalyticAt ℂ (fun u : ℂ => (b : ℂ) + u / (h K : ℂ)) w :=
    analyticAt_const.add analyticAt_id.div_const
  exact (analyticAt_const.mul
    ((analyticAt_const.mul hz).mul analyticAt_const).cexp').div_const

lemma highGoal_of_budget {K : ℕ} {ε : ℝ} (hk : 1 ≤ K) (hh : 1 ≤ h K)
    (hb : 10000 * Real.exp 14 * (1 + 2 * Real.log (h K)) / (R K ε)^2 ≤ noiseRate K / 5)
    (b : ℝ) : HighGoal K ε b := by
  have hh0 : 0 < h K := zero_lt_one.trans_le hh
  have hr : 0 < R K ε := Real.rpow_pos_of_pos hh0 _
  have hs : tailSet K ⊆ Icc 1 K := filter_subset _ _
  have ht := band_high_harmonic hk hh
  rw [tail_eq hk hh0] at ht
  let f := fun (y : Ω K) (w : ℂ) =>
    positiveSum K (tailSet K) y.2 ((b : ℂ) + w / (h K : ℂ))
  have hm (w : ℂ) (_ : ‖w‖ ≤ 7) : Measurable (fun y => f y w) := by
    simp only [f, high_series_eq]
    exact Phase.law_meas K _ _
  have hf (y : Ω K) (w : ℂ) (_ : ‖w‖ ≤ 7) : AnalyticAt ℂ (f y) w :=
    high_analytic K _ y.2 b w
  have hi (w : ℂ) (_ : ‖w‖ ≤ 7) : Integrable (fun y => ‖f y w‖^2) (law K) := by
    simp only [f, high_series_eq]
    exact Phase.law_sq_int K _ _
  have hC (w : ℂ) (hw : ‖w‖ ≤ 7) :
      (∫ y, ‖f y w‖^2 ∂law K) ≤ Real.exp 14 * (1 + 2 * Real.log (h K)) := by
    simp only [f, high_series_eq]
    exact (Phase.high_law hs hh0 b hw).trans
      (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
  obtain ⟨E, hEm, hE, hgood⟩ := exists_disk_bad (law K) f hm hf hi hC hr
  rw [← mul_assoc] at hE
  exact ⟨E, hEm, hE.trans hb, hgood⟩

lemma highGoal_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ b : ℝ, HighGoal K ε b := by
  filter_upwards [eventually_ge_atTop 1, h_tendsto.eventually_ge_atTop 1,
    high_budget_eventually he (Real.exp_pos 14)] with K hk hh hb
  exact highGoal_of_budget hk hh hb

end V17
end
end SourceHi

section SourceNo
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical
namespace V17

private def midNoise (K : ℕ) (ε b : ℝ) (y : Ω K) (w : ℂ) : ℂ :=
  let z := (b : ℂ) + w / (h K : ℂ)
  positiveSum K (mid K ε) (draw K ε y) z - pureSum K (mid K ε) y.1 z

private lemma midNoise_measurable (K : ℕ) (ε b : ℝ) (w : ℂ) :
    Measurable (fun y => midNoise K ε b y w) := by
  let z := (b : ℂ) + w / (h K : ℂ)
  let c := fun n : ℕ => Complex.exp (-Complex.I * z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
  have hpos : (fun y => positiveSum K (mid K ε) (draw K ε y) z) =
      fun y : Ω K => ∑ n ∈ mid K ε, c n * mult K y.1 n *
        e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) := by
    funext y
    refine sum_congr rfl fun n hn => ?_
    unfold c
    rw [e_draw_of_mem_mid K ε y hn]
    ring
  exact (hpos.symm ▸ measurable_mult_noise_sum K (mid K ε) c :
      Measurable (fun y => positiveSum K (mid K ε) (draw K ε y) z)).sub
    ((measurable_mult_twist K (mid K ε) z).comp measurable_fst)

private lemma midNoise_analytic (K : ℕ) (ε b : ℝ) (y : Ω K) (w : ℂ) :
    AnalyticAt ℂ (midNoise K ε b y) w := by
  refine Differentiable.analyticAt ?_ w
  unfold midNoise positiveSum pureSum
  fun_prop

private lemma midNoise_moment (K : ℕ) (ε b : ℝ) (w : ℂ) (hw : ‖w‖ ≤ 7) :
    Integrable (fun y => ‖midNoise K ε b y w‖ ^ 2) (law K) ∧
    (∫ y, ‖midNoise K ε b y w‖ ^ 2 ∂law K) ≤
      (2 * Real.pi * Real.exp 7)^2 * (1 + h K) / (h K)^4 := by
  let c := fun n : ℕ => Complex.exp (-Complex.I * ((b : ℂ) + w / (h K : ℂ)) *
    (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
  have hs : mid K ε ⊆ Icc 1 K := fun _ hn => (mem_sdiff.mp (mem_filter.mp hn).1).1
  have heq (y : Ω K) : midNoise K ε b y w =
      ∑ n ∈ mid K ε, mult K y.1 n *
        (e (2 * Real.pi * y.2 (Fin.ofNat (K+1) n) / (h K)^2) - 1) * c n := by
    simpa only [midNoise, positiveSum, pureSum, c, mul_div_assoc] using
      mult_noise_draw_sub K ε y c
  simp only [heq]
  exact noise_mult_law_moment K (mid K ε) c hs
    (fun n hn => mult_disk_coeff_le K b w hw n (hs hn))

theorem noiseGoal_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K in atTop, ∀ b : ℝ, NoiseGoal K ε b := by
  let C := 2 * (2 * Real.pi * Real.exp 7)^2
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [h_tendsto.eventually_ge_atTop 1,
    noise_budget_eventually he hC] with K hh hbudget
  intro b
  have hh0 : 0 < h K := lt_of_lt_of_le zero_lt_one hh
  have hr : 0 < R K ε := Real.rpow_pos_of_pos hh0 _
  have hbound : (2 * Real.pi * Real.exp 7)^2 * (1 + h K) / (h K)^4 ≤ C := by
    rw [div_le_iff₀ (pow_pos hh0 4)]
    have hh4 : h K ≤ (h K)^4 := le_self_pow₀ hh (by decide)
    calc
      _ ≤ (2 * Real.pi * Real.exp 7)^2 * (2 * (h K)^4) :=
        mul_le_mul_of_nonneg_left (by linarith only [hh, hh4]) (sq_nonneg _)
      _ = C * (h K)^4 := by unfold C; ring
  obtain ⟨E, hm, hE, hg⟩ := exists_disk_bad (law K) (midNoise K ε b)
    (fun w _ => midNoise_measurable K ε b w)
    (fun y w _ => midNoise_analytic K ε b y w)
    (fun w hw => (midNoise_moment K ε b w hw).1)
    (fun w hw => (midNoise_moment K ε b w hw).2.trans hbound) hr
  exact ⟨E, hm, hE.trans hbudget, hg⟩

end V17
end
end SourceNo

section SourceWhole
noncomputable section
open MeasureTheory Filter Finset
open scoped Classical ComplexConjugate
namespace V17

private lemma whole_three_sq {r p q x y : ℂ} {B E : ℝ}
    (hr : ‖r‖ ≤ B) (hp : ‖p‖ ≤ E) (hq : ‖q‖ ≤ E) :
    ‖r + p * x + q * star y‖ ^ 2 ≤
      3 * (B ^ 2 + E ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  have h1 := (norm_add_le (r + p * x) (q * star y)).trans
    (add_le_add (norm_add_le r (p * x)) le_rfl)
  rw [norm_mul, norm_mul, norm_star] at h1
  have h2 := h1.trans (add_le_add
    (add_le_add hr (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _)))
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  nlinarith only [sq_nonneg (B - E * ‖x‖), sq_nonneg (B - E * ‖y‖),
    sq_nonneg (E * ‖x‖ - E * ‖y‖)]

/-- A uniform second moment for the full cosine sum from the two reflected sums. -/
theorem whole_F_moment_of_T {G : ℂ → ℂ} {K : ℕ} {ε B C : ℝ} {z : ℂ}
    (hh : 1 ≤ h K) (hr : ‖rr K z‖ ≤ B) (ht : |(theta G z).im| ≤ 8)
    (hx : Integrable (fun y => ‖positiveSum K (Icc 1 K) (draw K ε y) z‖ ^ 2) (law K) ∧
      (∫ y, ‖positiveSum K (Icc 1 K) (draw K ε y) z‖ ^ 2 ∂law K) ≤ C * h K)
    (hy : Integrable (fun y => ‖positiveSum K (Icc 1 K) (draw K ε y) (conj z)‖ ^ 2) (law K) ∧
      (∫ y, ‖positiveSum K (Icc 1 K) (draw K ε y) (conj z)‖ ^ 2 ∂law K) ≤ C * h K) :
    Integrable (fun y => ‖F G K (draw K ε y) z‖ ^ 2) (law K) ∧
    (∫ y, ‖F G K (draw K ε y) z‖ ^ 2 ∂law K) ≤
      3 * (B ^ 2 + 2 * (Real.exp 8) ^ 2 * C) * h K := by
  have hp : ‖Complex.exp (Complex.I * theta G z)‖ ≤ Real.exp 8 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa [Complex.mul_re] using (neg_le_abs (theta G z).im).trans ht
  have hq : ‖Complex.exp (-Complex.I * theta G z)‖ ≤ Real.exp 8 := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    simpa [Complex.mul_re] using (abs_le.mp ht).2
  let g := fun y : Ω K => 3 * (B ^ 2 + (Real.exp 8) ^ 2 *
    (‖positiveSum K (Icc 1 K) (draw K ε y) z‖ ^ 2 +
     ‖positiveSum K (Icc 1 K) (draw K ε y) (conj z)‖ ^ 2))
  have hg : Integrable g (law K) :=
    ((integrable_const (B ^ 2)).add ((hx.1.add hy.1).const_mul ((Real.exp 8)^2))).const_mul 3
  have hb (y : Ω K) : ‖F G K (draw K ε y) z‖ ^ 2 ≤ g y := by
    rw [F_eq_T]
    exact whole_three_sq hr hp hq
  have hi : Integrable (fun y => ‖F G K (draw K ε y) z‖ ^ 2) (law K) :=
    hg.mono_nonneg ((jsF_measurable G K ε z).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hb)
  refine ⟨hi, (integral_mono hi hg hb).trans ?_⟩
  have hsum : Integrable (fun y => (Real.exp 8)^2 *
      (‖positiveSum K (Icc 1 K) (draw K ε y) z‖ ^ 2 +
       ‖positiveSum K (Icc 1 K) (draw K ε y) (conj z)‖ ^ 2)) (law K) :=
    (hx.1.add hy.1).const_mul _
  unfold g
  rw [integral_const_mul, integral_add (integrable_const (B^2)) hsum,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_add hx.1 hy.1]
  have h0 := mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) (sq_nonneg (Real.exp 8))
  nlinarith only [h0, mul_le_mul_of_nonneg_left hh (sq_nonneg B)]

/-- In the middle block, fixing the second coordinate changes each coefficient
by a factor of modulus one. -/
theorem whole_mid_parseval {K : ℕ} {ε : ℝ} {s : Finset ℕ}
    (hs : s ⊆ mid K ε) (c : ℕ → ℂ) :
    Integrable (fun y => ‖Phase.series K s c (draw K ε y)‖ ^ 2) (law K) ∧
    (∫ y, ‖Phase.series K s c (draw K ε y)‖ ^ 2 ∂law K) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
  let d := fun (n : ℕ) (v : X K) =>
    e (2 * Real.pi * v (Fin.ofNat (K+1) n) / (h K)^2) * c n
  have hsub : s ⊆ Icc 1 K := fun _ hn => (mem_sdiff.mp (mem_filter.mp (hs hn)).1).1
  have hd (n) (_ : n ∈ s) : Continuous (d n) := by
    unfold d e
    fun_prop
  obtain ⟨hi, _, he⟩ := mult_law_parseval K s d hsub hd
  have hid (y : Ω K) : Phase.series K s c (draw K ε y) =
      ∑ n ∈ s, mult K y.1 n * d n y.2 := by
    unfold Phase.series Phase.term Phase.unitPhase
    refine sum_congr rfl fun n hn => ?_
    rw [e_draw_of_mem_mid K ε y (hs hn), mul_assoc]
  have hd' (v : X K) : (∑ n ∈ s, ‖d n v‖ ^ 2) = ∑ n ∈ s, ‖c n‖ ^ 2 := by
    have hu (u : ℝ) : ‖e u‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
    simp only [d, norm_mul, hu, one_mul]
  simp_rw [hid]
  refine ⟨hi, he.trans ?_⟩
  simp_rw [hd']
  simp

set_option maxHeartbeats 600000 in
/-- A second moment bound for any subsystem of the drawn phases. -/
theorem whole_draw_moment {K : ℕ} (ε : ℝ) {s : Finset ℕ}
    (hs : s ⊆ Icc 1 K) (c : ℕ → ℂ) :
    Integrable (fun y => ‖Phase.series K s c (draw K ε y)‖ ^ 2) (law K) ∧
    (∫ y, ‖Phase.series K s c (draw K ε y)‖ ^ 2 ∂law K) ≤
      2 * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  let m := s ∩ mid K ε
  let a := s \ m
  have hm : m ⊆ s := inter_subset_left
  have ha : a ⊆ Icc 1 K := sdiff_subset.trans hs
  have hid (y : Ω K) : Phase.series K s c (draw K ε y) =
      Phase.series K a c y.2 + Phase.series K m c (draw K ε y) := by
    unfold Phase.series
    rw [← sum_sdiff hm, add_left_inj]
    refine sum_congr rfl fun n hn => ?_
    have hn' : n ∉ mid K ε := fun hnm =>
      (mem_sdiff.mp hn).2 (mem_inter.mpr ⟨(mem_sdiff.mp hn).1, hnm⟩)
    unfold Phase.term Phase.unitPhase
    rw [e_draw_of_notMem_mid K ε y (mem_Icc.mp (ha hn)).2 hn']
  obtain ⟨hi, he⟩ := whole_mid_parseval (K := K) (ε := ε)
    (show m ⊆ mid K ε from inter_subset_right) c
  have hj := Phase.law_sq_int K a c
  let g := fun y : Ω K => 2 * (‖Phase.series K a c y.2‖ ^ 2 +
    ‖Phase.series K m c (draw K ε y)‖ ^ 2)
  have hg : Integrable g (law K) := (hj.add hi).const_mul 2
  have hb (y : Ω K) : ‖Phase.series K s c (draw K ε y)‖ ^ 2 ≤ g y := by
    rw [hid]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    unfold g
    nlinarith only [sq_nonneg (‖Phase.series K a c y.2‖ - ‖Phase.series K m c (draw K ε y)‖)]
  have hf := (Phase.series_meas K s c).comp (measurable_draw K ε)
  have hi' : Integrable (fun y => ‖Phase.series K s c (draw K ε y)‖ ^ 2) (law K) :=
    hg.mono_nonneg (hf.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hb)
  refine ⟨hi', (integral_mono hi' hg hb).trans_eq ?_⟩
  unfold g
  rw [integral_const_mul, integral_add hj hi, Phase.law_parseval ha c, he]
  unfold a
  rw [sum_sdiff hm]

/-- All real centres, all subsums, and every point of the radius-seven disk. -/
theorem whole_positiveSum_moment {K : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Icc 1 K) (hh : 1 ≤ h K) (ε b : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 7) :
    let z := (b : ℂ) + w / (h K : ℂ)
    Integrable (fun y => ‖positiveSum K s (draw K ε y) z‖ ^ 2) (law K) ∧
    (∫ y, ‖positiveSum K s (draw K ε y) z‖ ^ 2 ∂law K) ≤
      4 * (Real.exp 7) ^ 2 * h K := by
  intro z
  let c := fun n : ℕ => Complex.exp (-Complex.I * z * (Real.log n : ℂ)) / (Real.sqrt n : ℂ)
  have hid (y : Ω K) : positiveSum K s (draw K ε y) z =
      Phase.series K s c (draw K ε y) := by
    simp only [positiveSum, Phase.series, Phase.term, Phase.unitPhase, c, mul_div_assoc]
  simp_rw [hid]
  obtain ⟨hi, he⟩ := whole_draw_moment ε hs c
  have hc := mult_coeff_sq_le K s c (Real.exp 7) hs
    (fun n hn => mult_disk_coeff_le K b w hw n (hs hn))
  refine ⟨hi, he.trans ?_⟩
  nlinarith only [hc, mul_le_mul_of_nonneg_left hh (sq_nonneg (Real.exp 7))]

theorem wholeGoal_of_bounds {G : ℂ → ℂ} {K : ℕ} {B b : ℝ}
    (hh : 1 ≤ h K) (ε : ℝ)
    (hr : ∀ w : ℂ, ‖w‖ ≤ 7 → ‖rr K ((b : ℂ) + w / (h K : ℂ))‖ ≤ B)
    (ht : ∀ w : ℂ, ‖w‖ ≤ 7 → |(theta G ((b : ℂ) + w / (h K : ℂ))).im| ≤ 8) :
    WholeGoal G K ε (3 * (B ^ 2 + 2 * (Real.exp 8) ^ 2 * (4 * (Real.exp 7) ^ 2))) b := by
  intro w hw z
  refine whole_F_moment_of_T hh (hr w hw) (ht w hw)
    (whole_positiveSum_moment (Subset.rfl) hh ε b hw) ?_
  have hw' : ‖conj w‖ ≤ 7 := by rwa [Complex.norm_conj]
  simpa only [z, map_add, map_div₀, Complex.conj_ofReal] using
    whole_positiveSum_moment (s := Icc 1 K) (Subset.rfl) hh ε b hw'

/-- The constant and large-K threshold can be chosen uniformly in ε. -/
theorem wholeGoal_uniform {G : ℂ → ℂ} (hG : LG G) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ ε b : ℝ, inZone K b → WholeGoal G K ε C b := by
  obtain ⟨B, hB, hr⟩ := rr_local
  refine ⟨3 * (B ^ 2 + 2 * (Real.exp 8) ^ 2 * (4 * (Real.exp 7) ^ 2)), by positivity, ?_⟩
  filter_upwards [hr, theta_local G hG, h_tendsto.eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 70] with K hrK htK hh hk
  intro ε b hb
  refine wholeGoal_of_bounds hh ε (fun w hw => (hrK b hb.1 hb.2 w hw).2) ?_
  intro w hw
  have hd : 70 / ((K : ℝ) * h K) ≤ 1 := by
    have h70 := hk.trans (le_mul_of_one_le_right (by positivity : 0 ≤ (K : ℝ)) hh)
    exact (div_le_iff₀ (by linarith : 0 < (K : ℝ) * h K)).mpr (by linarith)
  have he := (Complex.abs_im_le_norm _).trans ((htK b hb.1 hb.2 w hw).2.2.trans hd)
  rw [Complex.sub_im, Complex.sub_im, theta_ofReal_im G hG, sub_zero] at he
  obtain ⟨hw1, hw2⟩ := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
  rw [abs_le] at he ⊢
  constructor <;> linarith

theorem wholeGoal_eventually {G : ℂ → ℂ} (hG : LG G) (ε : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K in atTop, ∀ b, inZone K b → WholeGoal G K ε C b := by
  obtain ⟨C, hC, h⟩ := wholeGoal_uniform hG
  exact ⟨C, hC, h.mono fun _ hk => hk ε⟩

end V17
end
end SourceWhole
