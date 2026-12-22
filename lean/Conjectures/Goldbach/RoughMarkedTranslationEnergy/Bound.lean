import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Defs

open MeasureTheory
noncomputable section
namespace QMark

private lemma cs {g : ℝ → ℝ} {v t : ℝ} (ht : 0 < t)
    (hg : IntegrableOn g (Set.Icc v (v+t)))
    (hg2 : IntegrableOn (fun s => (g s)^2) (Set.Icc v (v+t))) :
    (∫ s in Set.Icc v (v+t), g s)^2 ≤
      t * ∫ s in Set.Icc v (v+t), (g s)^2 := by
  let a := ∫ s in Set.Icc v (v+t), g s
  have hc : (∫ _s in Set.Icc v (v+t), a^2) = t*a^2 := by
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal ht.le]
  have hn : 0 ≤ ∫ s in Set.Icc v (v+t), (t*g s-a)^2 :=
    integral_nonneg fun _ => sq_nonneg _
  have he : (∫ s in Set.Icc v (v+t), (t*g s-a)^2) =
      t^2*(∫ s in Set.Icc v (v+t), (g s)^2) - 2*t*a*a + t*a^2 := by
    calc
      _ = ∫ s in Set.Icc v (v+t), (t^2*(g s)^2 - (2*t*a)*g s) + a^2 := by
        congr 1
        ext s
        ring
      _ = _ := by
        have hi1 : IntegrableOn (fun s => t^2*(g s)^2) (Set.Icc v (v+t)) := hg2.const_mul _
        have hi2 : IntegrableOn (fun s => (2*t*a)*g s) (Set.Icc v (v+t)) := hg.const_mul _
        have hi3 : Integrable (fun s => t^2*(g s)^2 - (2*t*a)*g s)
            (volume.restrict (Set.Icc v (v+t))) := by
          have heq : ((fun s => t^2*(g s)^2) - (fun s => (2*t*a)*g s)) =
              (fun s => t^2*(g s)^2 - (2*t*a)*g s) := rfl
          rw [← heq]
          exact hi1.sub hi2
        rw [integral_add hi3 (integrable_const (a^2))]
        rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul, hc]
  rw [he] at hn
  apply le_of_not_gt
  intro hh
  have := mul_pos ht (sub_pos.mpr hh)
  change 0 < t * (a^2 - t * ∫ s in Set.Icc v (v+t), (g s)^2) at this
  nlinarith

private lemma sliding {q : ℝ → ℝ} (hq : IntegrableOn q D)
    (hq0 : ∀ s, 0 ≤ q s) {t : ℝ} (ht : 0 < t) (_ht1 : t ≤ 1) :
    IntegrableOn (fun v => ∫ s in Set.Icc v (v+t), q s) (Set.Icc 0 (1-t)) ∧
    (∫ v in Set.Icc 0 (1-t), ∫ s in Set.Icc v (v+t), q s) ≤
      t * ∫ s in D, q s := by
  let I := Set.Icc (0:ℝ) (1-t)
  let E : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 ≤ p.1+t}
  have hE : MeasurableSet E := (measurableSet_le measurable_fst measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const t))
  let F : ℝ × ℝ → ℝ := E.indicator (fun p => q p.2)
  have hi : Integrable F ((volume.restrict I).prod (volume.restrict D)) :=
    (hq.comp_snd (volume.restrict I)).indicator hE
  have hrow : ∀ v ∈ I, (∫ s in D, F (v,s)) = ∫ s in Set.Icc v (v+t), q s := by
    intro v hv
    have hs : Set.Icc v (v+t) ⊆ D := by
      intro s hs
      exact ⟨hv.1.trans hs.1, by linarith [hv.2, hs.2]⟩
    change (∫ s in D, (Set.Icc v (v+t)).indicator q s) = _
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr hs]
  have hc : (fun v => ∫ s in D, F (v,s)) =ᵐ[volume.restrict I]
      (fun v => ∫ s in Set.Icc v (v+t), q s) :=
    (ae_restrict_mem measurableSet_Icc).mono hrow
  refine ⟨hi.integral_prod_left.congr hc, ?_⟩
  rw [← integral_congr_ae hc]
  rw [integral_integral_swap (f := fun v s => F (v,s)) hi]
  rw [← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_right (hq.const_mul t)
  filter_upwards with s
  have he : (fun v => F (v,s)) = (Set.Icc (s-t) s).indicator (fun _ => q s) := by
    ext v
    have hiff : (v,s) ∈ E ↔ v ∈ Set.Icc (s-t) s := by
      change (v ≤ s ∧ s ≤ v+t) ↔ (s-t ≤ v ∧ v ≤ s)
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    by_cases hv : v ∈ Set.Icc (s-t) s
    · dsimp only [F]
      rw [Set.indicator_of_mem (hiff.mpr hv), Set.indicator_of_mem hv]
    · dsimp only [F]
      rw [Set.indicator_of_notMem (fun h => hv (hiff.mp h)), Set.indicator_of_notMem hv]
  rw [he, integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  calc
    _ ≤ ∫ v in Set.Icc (s-t) s, q s :=
      setIntegral_mono_set (integrable_const _) (Filter.Eventually.of_forall fun _ => hq0 s)
        (Filter.Eventually.of_forall Set.inter_subset_left)
    _ = t*q s := by
      simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal ht.le]

private lemma k_bound {f g : ℝ → ℝ} (hf : ContinuousOn f D)
    (hg : IntegrableOn g D) (hg2 : IntegrableOn (fun s => (g s)^2) D)
    (hft : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      f t - f s = ∫ u in Set.Icc s t, g u)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    K f t ≤ t^2 * ∫ s in D, (g s)^2 := by
  let I := Set.Icc (0:ℝ) (1-t)
  have hleft : Set.MapsTo (fun v : ℝ => v) I D := by
    intro v hv
    exact ⟨hv.1, by linarith [hv.2]⟩
  have hright : Set.MapsTo (fun v : ℝ => v+t) I D := by
    intro v hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcont : ContinuousOn (fun v => (f (v+t)-f v)^2) I :=
    ((hf.comp (continuous_id.add continuous_const).continuousOn hright).sub
      (hf.mono hleft)).pow 2
  have hsl := sliding hg2 (fun s => sq_nonneg (g s)) ht ht1
  calc
    K f t ≤ ∫ v in I, t * ∫ s in Set.Icc v (v+t), (g s)^2 := by
      apply integral_mono_ae hcont.integrableOn_Icc (hsl.1.const_mul t)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hsub : Set.Icc v (v+t) ⊆ D := by
        intro s hs
        exact ⟨hv.1.trans hs.1, hs.2.trans (hright hv).2⟩
      rw [hft v (v+t) hv.1 (by linarith) (hright hv).2]
      exact cs ht (hg.mono_set hsub) (hg2.mono_set hsub)
    _ = t * (∫ v in I, ∫ s in Set.Icc v (v+t), (g s)^2) := integral_const_mul _ _
    _ ≤ _ := by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsl.2 ht.le

private lemma k_meas {f : ℝ → ℝ} (hf : ContinuousOn f D) :
    AEStronglyMeasurable (K f) (volume.restrict D) := by
  let c : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hcd : ∀ x, c x ∈ D := by
    intro x
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  let F := f ∘ c
  have hF : Continuous F := hf.comp_continuous hc hcd
  have he : ∀ x ∈ D, F x = f x := by
    intro x hx
    change f (max 0 (min 1 x)) = f x
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let E : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ 1-p.1}
  have hE : MeasurableSet E := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
  let H : ℝ × ℝ → ℝ := E.indicator (fun p => (F (p.2+p.1)-F p.2)^2)
  have hH : Measurable H :=
    (((hF.measurable.comp (measurable_snd.add measurable_fst)).sub
      (hF.measurable.comp measurable_snd)).pow_const 2).indicator hE
  have hm := hH.stronglyMeasurable.integral_prod_right' (ν := volume)
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet D from measurableSet_Icc)] with t ht
  change (∫ v, H (t,v)) = K f t
  change (∫ v, (Set.Icc 0 (1-t)).indicator (fun v => (F (v+t)-F v)^2) v) = _
  rw [integral_indicator measurableSet_Icc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro v hv
  change (F (v+t)-F v)^2 = (f (v+t)-f v)^2
  rw [he v ⟨hv.1, by linarith [hv.2, ht.1]⟩,
    he (v+t) ⟨by linarith [hv.1, ht.1], by linarith [hv.2]⟩]

private lemma model_integral {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun t => t ^ (-(1/2):ℝ) - h d*t) (Set.Icc 0 d) ∧
    (∫ t in Set.Icc 0 d, t ^ (-(1/2):ℝ) - h d*t) = 3/2 * Real.sqrt d := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(1/2):ℝ)) (Set.Icc 0 d) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have hj : IntegrableOn (fun t : ℝ => h d*t) (Set.Icc 0 d) :=
    (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
  refine ⟨hi.sub hj, ?_⟩
  rw [integral_sub hi hj, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hd.le, integral_rpow (Or.inl (by norm_num)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd.le]
  rw [show (fun t : ℝ => t) = (fun t => t^1) by ext; simp, integral_pow]
  norm_num [h, Real.zero_rpow, ← Real.sqrt_eq_rpow]
  have hs := Real.sq_sqrt hd.le
  have hp := Real.sqrt_pos.2 hd
  field_simp
  nlinarith

theorem energy {f g : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1/25)
    (hf : ContinuousOn f D) (hg : IntegrableOn g D)
    (hg2 : IntegrableOn (fun t => (g t)^2) D)
    (hft : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      f t - f s = ∫ u in Set.Icc s t, g u) :
    IntegrableOn (R f d) (Set.Icc 0 d) ∧
    (∫ t in Set.Icc 0 d, R f d t) ≤
      3 / 2 * Real.sqrt d * (∫ t in D, (g t)^2) := by
  let J := ∫ t in D, (g t)^2
  have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
  have hd' : d ≤ 1 := by linarith
  have hsub : Set.Icc 0 d ⊆ D := fun _ hx => ⟨hx.1, hx.2.trans hd'⟩
  have hm : AEStronglyMeasurable (R f d) (volume.restrict (Set.Icc 0 d)) := by
    have hb : Measurable (b d) := by
      unfold b h
      fun_prop
    exact ((hb.aemeasurable.mul ((k_meas hf).mono_measure
      (Measure.restrict_mono hsub le_rfl)).aemeasurable).div measurable_id.aemeasurable).aestronglyMeasurable
  have hpoint : ∀ t ∈ Set.Ioc 0 d, 0 ≤ R f d t ∧
      R f d t ≤ (t ^ (-(1/2):ℝ) - h d*t)*J := by
    intro t ht
    have ht0 := ht.1
    have hs := Real.sqrt_pos.2 ht0
    have hdS := Real.sqrt_pos.2 hd
    have hh : h d ≤ h t := by
      unfold h
      apply one_div_le_one_div_of_le (mul_pos ht0 hs)
      exact mul_le_mul ht.2 (Real.sqrt_le_sqrt ht.2) hs.le hd.le
    have hb : b d t = h t - h d := max_eq_left (sub_nonneg.mpr hh)
    have hK : 0 ≤ K f t := integral_nonneg fun _ => sq_nonneg _
    have hk := k_bound hf hg hg2 hft ht0 (ht.2.trans hd')
    have hbt : 0 ≤ b d t := le_max_right _ _
    refine ⟨div_nonneg (mul_nonneg hbt hK) ht0.le, ?_⟩
    calc
      R f d t ≤ b d t * (t^2 * J) / t :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hbt) ht0.le
      _ = (t ^ (-(1/2):ℝ) - h d*t)*J := by
        rw [hb, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
        unfold h
        field_simp
  have hmodel := model_integral hd
  have hi : IntegrableOn (fun t => (t ^ (-(1/2):ℝ) - h d*t)*J) (Set.Icc 0 d) :=
    hmodel.1.mul_const J
  have hae : ∀ᵐ t ∂volume.restrict (Set.Icc 0 d), 0 ≤ R f d t ∧
      R f d t ≤ (t ^ (-(1/2):ℝ) - h d*t)*J := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_mem measurableSet_Ioc).mono hpoint
  have hr : IntegrableOn (R f d) (Set.Icc 0 d) := by
    apply hi.mono' hm
    filter_upwards [hae] with t hh
    simpa [Real.norm_of_nonneg hh.1] using hh.2
  refine ⟨hr, ?_⟩
  calc
    _ ≤ ∫ t in Set.Icc 0 d, (t ^ (-(1/2):ℝ) - h d*t)*J :=
      integral_mono_ae hr hi (hae.mono fun _ hh => hh.2)
    _ = _ := by rw [integral_mul_const, hmodel.2]

end QMark
