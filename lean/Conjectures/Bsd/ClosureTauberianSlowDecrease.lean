import Mathlib
open MeasureTheory

open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace Taub68

theorem fub {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ}
    (hm : Measurable f) (hb : ∀ t, |f t| ≤ B) (hz : ∀ t, t < 0 → f t = 0)
    (hL : ∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t)
    (g : 𝓢(ℝ, ℂ)) (x σ : ℝ) (hσ : 0 < σ) :
    (∫ t : ℝ, Complex.exp (-(σ:ℂ) * t) * f t * 𝓕 g (t-x)) =
      𝓕 (fun u : ℝ => g u * L ((σ:ℂ) + 2 * Real.pi * u * Complex.I)) (-x) := by
  let φ (t : ℝ) := Complex.exp (-(σ:ℂ) * t) * f t
  have hφm : Measurable φ := by unfold φ; fun_prop
  have hφ : Integrable φ := by
    have hexp : IntegrableOn (fun t : ℝ => Real.exp (-σ * t)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0)
    apply Integrable.mono' (((integrable_indicator_iff measurableSet_Ici).mpr hexp).mul_const B)
      hφm.aestronglyMeasurable
    refine ae_of_all _ fun t => ?_
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
      simpa [φ, Complex.norm_exp] using
        mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos (-σ*t)).le
    · simp [φ, hz t (lt_of_not_ge ht), Set.indicator_of_notMem
        (show t ∉ Set.Ici (0:ℝ) from ht)]
  let χ (u w : ℝ) := Complex.exp ((↑(-2 * Real.pi * u * w) : ℂ) * Complex.I)
  let K (t u : ℝ) := φ t * (χ u (t-x) * g u)
  have hK : Integrable (Function.uncurry K) (volume.prod volume) := by
    have hg : Integrable (fun u => g u) := g.integrable
    refine (hφ.mul_prod hg).mono ?_ (ae_of_all _ fun p => ?_)
    · have hgc : Continuous (fun u => g u) := g.continuous
      apply Measurable.aestronglyMeasurable
      unfold Function.uncurry K χ
      fun_prop
    · simp [Function.uncurry, K, χ, Complex.norm_exp]
  have hs (u : ℝ) : 0 < ((σ:ℂ) + 2 * Real.pi * u * Complex.I).re := by
    simpa using hσ
  calc
    _ = ∫ t : ℝ, ∫ u : ℝ, K t u := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change φ t * 𝓕 (g : ℝ → ℂ) (t-x) = ∫ u : ℝ, φ t * (χ u (t-x) * g u)
      rw [Real.fourier_real_eq_integral_exp_smul, integral_const_mul]
      simp only [smul_eq_mul, χ]
    _ = ∫ u : ℝ, ∫ t : ℝ, K t u := integral_integral_swap hK
    _ = _ := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [smul_eq_mul, hL _ (hs u), ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [K, φ, χ]
      have he : Complex.exp (-(σ:ℂ) * t) *
            Complex.exp ((↑(-2 * Real.pi * u * (t-x)) : ℂ) * Complex.I) =
          Complex.exp ((↑(-2 * Real.pi * u * -x) : ℂ) * Complex.I) *
            Complex.exp (-((σ:ℂ) + 2 * Real.pi * u * Complex.I) * t) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      linear_combination (f t : ℂ) * g u * he

end Taub68

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform

namespace Taub68

theorem extendTest {f : ℝ → ℝ} {B : ℝ} (hm : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (ht : ∀ g : 𝓢(ℝ, ℂ), HasCompactSupport g →
      Tendsto (fun x : ℝ => ∫ t : ℝ, (f t:ℂ) * 𝓕 g (t-x)) atTop (nhds 0)) :
    ∀ g : 𝓢(ℝ, ℂ), Tendsto (fun x : ℝ => ∫ t : ℝ, (f t:ℂ) * g (t-x)) atTop (nhds 0) := by
  intro g
  let L := SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure ℝ)
  let T (u : 𝓢(ℝ, ℂ)) (x : ℝ) := ∫ t : ℝ, (f t:ℂ) * u (t-x)
  have hT (u : 𝓢(ℝ, ℂ)) (x : ℝ) : T u x = ∫ t : ℝ, (f (t+x):ℂ) * u t := by
    unfold T
    rw [← integral_add_right_eq_self (fun t : ℝ => (f t:ℂ) * u (t-x)) x]
    simp only [add_sub_cancel_right]
  have hbound (u : 𝓢(ℝ, ℂ)) (x t : ℝ) :
      ‖(f (t+x):ℂ) * u t‖ ≤ B * ‖u t‖ := by
    rw [norm_mul,Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  have hi (u : 𝓢(ℝ, ℂ)) (x : ℝ) : Integrable (fun t : ℝ => (f (t+x):ℂ) * u t) := by
    apply (u.integrable.norm.const_mul B).mono' _ (Eventually.of_forall (hbound u x))
    exact (show Measurable (fun t : ℝ => (f (t+x):ℂ) * u t) from by fun_prop).aestronglyMeasurable
  have herr (u : 𝓢(ℝ, ℂ)) (x : ℝ) : ‖T g x - T u x‖ ≤ B * ‖L (g-u)‖ := by
    rw [hT,hT,← integral_sub (hi g x) (hi u x)]
    change _ ≤ B * ‖(g-u).toLp 1 (volume : Measure ℝ)‖
    rw [SchwartzMap.norm_toLp_one,← integral_const_mul]
    apply norm_integral_le_of_norm_le ((g-u).integrable.norm.const_mul B)
    apply Eventually.of_forall
    intro t
    rw [← mul_sub]
    exact hbound (g-u) x t
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let U := {u : 𝓢(ℝ, ℂ) | B * ‖L (g - 𝓕 u)‖ < ε/2}
  have hopen : IsOpen U := by
    apply isOpen_lt _ continuous_const
    fun_prop
  have hne : U.Nonempty := by
    refine ⟨𝓕⁻ g, ?_⟩
    change B * ‖L (g - 𝓕 (𝓕⁻ g))‖ < ε/2
    simpa using half_pos hε
  obtain ⟨u,hu,hεu⟩ := SchwartzMap.dense_hasCompactSupport.exists_mem_open hopen hne
  change B * ‖L (g - 𝓕 u)‖ < ε/2 at hεu
  filter_upwards [Metric.tendsto_nhds.mp (ht u hu) (ε/2) (half_pos hε)] with x hx
  change dist (T g x) 0 < ε
  calc
    _ ≤ dist (T g x) (T (𝓕 u) x) + dist (T (𝓕 u) x) 0 := dist_triangle _ _ _
    _ < ε/2 + ε/2 := add_lt_add (by rw [dist_eq_norm]; exact (herr (𝓕 u) x).trans_lt hεu) hx
    _ = ε := add_halves ε

end Taub68

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform ContDiff

namespace Taub68

theorem finish {f : ℝ → ℝ} {B : ℝ} (hm : Measurable f) (hb : ∀ t, |f t| ≤ B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ,
      0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε)
    (ht : ∀ g : 𝓢(ℝ, ℂ), Tendsto (fun x : ℝ => ∫ t : ℝ, (f t : ℂ) * g (t-x))
      atTop (nhds 0)) : Tendsto f atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ, hd, hs⟩ := h (ε / 2) (half_pos he)
  let φ : ContDiffBump (δ / 2) :=
    ⟨δ / 2 / 2, δ / 2, half_pos (half_pos hd), half_lt_self (half_pos hd)⟩
  let w := φ.normed volume
  have hw : ∫ t, w t = 1 := φ.integral_normed
  have hi : Integrable w := φ.integrable_normed
  have hw0 (t : ℝ) : 0 ≤ w t := φ.nonneg_normed t
  have supp (t : ℝ) (ht : w t ≠ 0) : 0 ≤ t ∧ t ≤ δ := by
    have hmem : t ∈ Function.support (φ.normed volume) := ht
    rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hmem
    change -(δ / 2) < t - δ / 2 ∧ t - δ / 2 < δ / 2 at hmem
    constructor <;> linarith
  have hc : HasCompactSupport (Complex.ofReal ∘ w) :=
    φ.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hdif : ContDiff ℝ ∞ (Complex.ofReal ∘ w) :=
    Complex.ofRealCLM.contDiff.comp φ.contDiff_normed
  let g := hc.toSchwartzMap hdif
  let A := fun x : ℝ => ∫ t, f (t + x) * w t
  have ha (x : ℝ) : (∫ t : ℝ, (f t : ℂ) * g (t-x)) = (A x : ℂ) := by
    rw [← integral_add_right_eq_self _ x]
    change (∫ t : ℝ, (f (t+x) : ℂ) * (w (t+x-x) : ℂ)) = _
    simp only [add_sub_cancel_right, ← Complex.ofReal_mul, integral_complex_ofReal]
    rfl
  have htA : Tendsto A atTop (nhds 0) := by
    have hz := (Complex.continuous_re.tendsto 0).comp (ht g)
    simpa only [Function.comp_def, ha, Complex.ofReal_re, Complex.zero_re] using hz
  have hiA (x : ℝ) : Integrable (fun t => f (t + x) * w t) := by
    apply hi.bdd_mul (c := B)
    · exact (hm.comp (measurable_id.add_const x)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => hb (t + x))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htA _ (half_pos he))
  have hsmall (t : ℝ) (ht : N ≤ t) : -(ε / 2) < A t ∧ A t < ε / 2 := by
    simpa [Real.dist_eq, abs_lt] using hN t ht
  filter_upwards [eventually_ge_atTop (max N 0 + δ)] with x hx
  have hx0 : 0 ≤ x - δ := by linarith [le_max_right N (0 : ℝ)]
  have hxN : N ≤ x - δ := by linarith [le_max_left N (0 : ℝ)]
  have lower : f x - ε / 2 ≤ A x := by
    have hcmp := integral_mono (hi.const_mul (f x - ε / 2)) (hiA x) (by
      intro t
      by_cases ht : w t = 0
      · simp [ht]
      obtain ⟨h0, h1⟩ := supp t ht
      apply mul_le_mul_of_nonneg_right _ (hw0 t)
      exact sub_le_iff_le_add.mpr (hs x (t+x) (by linarith) (by linarith) (by linarith)))
    rw [integral_const_mul, hw, mul_one] at hcmp
    exact hcmp
  have upper : A (x - δ) ≤ f x + ε / 2 := by
    have hcmp := integral_mono (hiA (x - δ)) (hi.const_mul (f x + ε / 2)) (by
      intro t
      by_cases ht : w t = 0
      · simp [ht]
      obtain ⟨h0, h1⟩ := supp t ht
      apply mul_le_mul_of_nonneg_right _ (hw0 t)
      exact hs (t + (x - δ)) x (by linarith) (by linarith) (by linarith))
    rw [integral_const_mul, hw, mul_one] at hcmp
    exact hcmp
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [(hsmall _ hxN).1], by linarith [(hsmall x (by linarith)).2]⟩

end Taub68

open MeasureTheory Filter FourierTransform SchwartzMap
open scoped Topology
namespace Taub68

private theorem limitLeft {f : ℝ → ℝ} {B : ℝ}
    (hm : Measurable f) (hb : ∀ t, |f t| ≤ B) (hz : ∀ t, t < 0 → f t = 0)
    (g : 𝓢(ℝ,ℂ)) (x : ℝ) :
    Tendsto (fun σ : ℝ => ∫ t : ℝ, Complex.exp (-(σ:ℂ) * t) * f t * g (t-x))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t : ℝ, (f t : ℂ) * g (t-x))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => B * ‖g (t-x)‖)
  · exact Eventually.of_forall (fun σ => by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    change 0 < σ at hσ
    refine ae_of_all _ fun t => ?_
    rw [norm_mul,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rcases le_or_gt 0 t with ht|ht
    · refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hb t)
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul,sub_zero,Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg hσ.le ht)
    · simpa [hz t ht] using hb t
  · simp only [sub_eq_add_neg]
    exact ((g.integrable.comp_add_right (-x)).norm.const_mul B)
  · refine ae_of_all _ fun t => ?_
    simpa using ((show Continuous (fun σ : ℝ =>
      Complex.exp (-(σ:ℂ) * t) * f t * g (t-x)) by fun_prop).continuousWithinAt
      (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto

private theorem limitRight {L : ℂ → ℂ} (hc : ContinuousOn L {s : ℂ | 0 ≤ s.re})
    (g : 𝓢(ℝ,ℂ)) (hg : HasCompactSupport g) (x : ℝ) :
    Tendsto (fun σ : ℝ => 𝓕 (fun u : ℝ => g u * L ((σ:ℂ) + 2 * Real.pi * u * Complex.I)) (-x))
      (𝓝[>] (0:ℝ)) (𝓝 (𝓕 (fun u : ℝ => g u * L (2 * Real.pi * u * Complex.I)) (-x))) := by
  let F := fun (σ u : ℝ) => Complex.exp (↑(-2 * Real.pi * u * -x) * Complex.I) •
    (g u * L ((max 0 σ : ℝ) + 2 * Real.pi * u * Complex.I))
  have ht : Continuous (Function.uncurry F) := by
    have hL : Continuous (fun p : ℝ × ℝ => L ((max 0 p.1 : ℝ) + 2 * Real.pi * p.2 * Complex.I)) := by
      apply hc.comp_continuous (by fun_prop)
      intro p
      simp [Complex.mul_re,Complex.mul_im]
    unfold F Function.uncurry
    have hg' : Continuous (fun p : ℝ × ℝ => g p.2) := by fun_prop
    have he' : Continuous (fun p : ℝ × ℝ => Complex.exp (↑(-2 * Real.pi * p.2 * -x) * Complex.I)) := by fun_prop
    exact he'.smul (hg'.mul hL)
  have he (σ : ℝ) (hs : 0 ≤ σ) :
      𝓕 (fun u : ℝ => g u * L ((σ:ℂ) + 2 * Real.pi * u * Complex.I)) (-x) =
        ∫ u in tsupport g, F σ u := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hh : F σ = fun u => Complex.exp (↑(-2 * Real.pi * u * -x) * Complex.I) •
        (g u * L ((σ:ℂ) + 2 * Real.pi * u * Complex.I)) := by simp only [F,max_eq_right hs]
    rw [← hh]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    simp [F,image_eq_zero_of_notMem_tsupport hu]
  have ht' := (continuous_parametric_integral_of_continuous (μ := volume) ht hg).continuousWithinAt
    (s := Set.Ioi (0:ℝ)) (x := 0)
  have hz := he 0 le_rfl
  simp only [Complex.ofReal_zero,zero_add] at hz
  rw [hz]
  exact ht'.tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with σ hσ
                               exact (he σ (le_of_lt hσ)).symm)
end Taub68

theorem Conjectures.Bsd.ClosureTauberianSlowDecrease : (by classical exact ∀ {f : ℝ → ℝ} {B : ℝ} {L : ℂ → ℂ}, Measurable f → (∀ t, |f t| ≤ B) → (∀ t, t < 0 → f t = 0) → ContinuousOn L {s : ℂ | 0 ≤ s.re} → (∀ s : ℂ, 0 < s.re → L s = ∫ t : ℝ, Complex.exp (-s * t) * f t) → (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + δ → f x ≤ f y + ε) → Filter.Tendsto f Filter.atTop (nhds 0)) := by
  intro f B L hm hb hz hc hL h
  apply Taub68.finish hm hb h
  apply Taub68.extendTest hm hb
  intro g hg
  have he (x : ℝ) : (∫ t : ℝ, (f t:ℂ) * 𝓕 g (t-x)) =
      𝓕 (fun u : ℝ => g u * L (2 * Real.pi * u * Complex.I)) (-x) := by
    apply tendsto_nhds_unique (Taub68.limitLeft hm hb hz (𝓕 g) x)
    apply (Taub68.limitRight hc g hg x).congr'
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact (Taub68.fub hm hb hz hL g x σ hσ).symm
  simp_rw [he]
  exact (Real.zero_at_infty_fourier _).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
