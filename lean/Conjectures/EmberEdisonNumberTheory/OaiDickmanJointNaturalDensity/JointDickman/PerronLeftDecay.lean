import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.FractionalPowerBoundary
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ZetaBounds_f9bc200277aa
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceTail
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.PrimeNumberTheoremAnd.ResidueCalcOnRectangles_ec4f493893aa
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.LaplaceMovingCutoff
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszDenominatorBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.Contractible
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.PrimeZetaPoleLog
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszHingeBounds
import Conjectures.EmberEdisonNumberTheory.OaiDickmanJointNaturalDensity.JointDickman.RieszSecantBounds

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaContourBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Complex

theorem zetaPole_compact_bound : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, ‖s‖ ≤ 6 → s ≠ 1 → ‖riemannZeta s‖ ≤ C/‖s-1‖ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 6).exists_bound_of_continuousOn
    zetaPoleFactor_differentiable.continuous.continuousOn
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun s hs hs1 => ?_⟩
  have hbound := hC s (by simpa only [Metric.mem_closedBall,dist_zero_right] using hs)
  rw [zetaPoleFactor_eq hs1,norm_mul] at hbound
  apply (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr
  calc
    _ = ‖s-1‖*‖riemannZeta s‖ := mul_comm _ _
    _ ≤ C := hbound
    _ ≤ max C 1 := le_max_left _ _

theorem zeta_fractional_power_high_bound : ∃ A C : ℝ,
    A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
    ∀ (z σ t : ℝ), 0 ≤ z → z ≤ 1 → 3 < |t| → σ ∈ Icc (1-A/Real.log |t|) 2 →
      ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖^z ≤ C*|t|^(1/2:ℝ) := by
  obtain ⟨A,hA,C,hC,hb⟩ := ZetaUpperBnd
  refine ⟨A,max 1 (2*C),hA,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro z σ t hz hz1 ht hσ
  have ht1 : 1 ≤ |t| := by linarith
  have hp : 1 ≤ |t|^(1/2:ℝ) := Real.one_le_rpow ht1 (by norm_num)
  by_cases hn : ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hn hz
      _ ≤ |t|^(1/2:ℝ) := hp
      _ ≤ max 1 (2*C)*|t|^(1/2:ℝ) := by
        exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) (le_max_left _ _)
  · calc
      _ ≤ ‖riemannZeta ((σ:ℂ)+(t:ℂ)*I)‖ := Real.rpow_le_self_of_one_le (le_of_not_ge hn) hz1
      _ ≤ C*Real.log |t| := hb σ t ht hσ
      _ ≤ C*(|t|^(1/2:ℝ)/(1/2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (abs_nonneg _) (by norm_num)) hC.le
      _ = (2*C)*|t|^(1/2:ℝ) := by ring
      _ ≤ max 1 (2*C)*|t|^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem zeta_left_contour_bound : ∃ A C : ℝ,
    A ∈ Ioc 0 (1/2) ∧ 0 < C ∧
    ∀ (δ T : ℝ), 0 < δ → δ ≤ 1/4 → 4 ≤ T → δ ≤ A/Real.log T →
      ∀ t : ℝ, |t| ≤ T → ‖riemannZeta (((1-δ:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ C/δ := by
  obtain ⟨A,hA,C₁,hC₁,hb⟩ := ZetaUpperBnd
  obtain ⟨C₀,hC₀,hcompact⟩ := zetaPole_compact_bound
  refine ⟨A,C₀+C₁,hA,add_pos hC₀ hC₁,?_⟩
  intro δ T hδ hδ4 hT hδA t htT
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hδlog : δ*Real.log T ≤ 1 := by
    have h := (le_div_iff₀ hlogT).mp hδA
    linarith [hA.2]
  by_cases ht : |t| ≤ 3
  · have hn : ‖(((1-δ:ℝ):ℂ)+(t:ℂ)*I)‖ ≤ 6 := by
      have h := Complex.norm_le_abs_re_add_abs_im (((1-δ:ℝ):ℂ)+(t:ℂ)*I)
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
        sub_zero,add_zero,add_im,mul_im,mul_one,zero_add] at h
      rw [abs_of_nonneg (by linarith : 0 ≤ 1-δ)] at h
      linarith
    have hs : (((1-δ:ℝ):ℂ)+(t:ℂ)*I) ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      simp only [add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero,one_re] at hr
      linarith
    have hd : δ ≤ ‖(((1-δ:ℝ):ℂ)+(t:ℂ)*I)-1‖ := by
      have h := Complex.abs_re_le_norm ((((1-δ:ℝ):ℂ)+(t:ℂ)*I)-1)
      simp only [sub_re,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_zero,one_re,sub_sub_cancel_left,abs_neg,abs_of_pos hδ] at h
      exact h
    calc
      _ ≤ C₀/‖(((1-δ:ℝ):ℂ)+(t:ℂ)*I)-1‖ := hcompact _ hn hs
      _ ≤ C₀/δ := div_le_div_of_nonneg_left hC₀.le hδ hd
      _ ≤ (C₀+C₁)/δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  · have ht3 : 3 < |t| := lt_of_not_ge ht
    have hlogt : 0 < Real.log |t| := Real.log_pos (by linarith)
    have hlogs : Real.log |t| ≤ Real.log T := Real.log_le_log (by linarith) htT
    have hd : δ ≤ A/Real.log |t| := hδA.trans
      (div_le_div_of_nonneg_left hA.1.le hlogt hlogs)
    calc
      _ ≤ C₁*Real.log |t| := hb (1-δ) t ht3 ⟨by linarith,by linarith⟩
      _ ≤ C₁*Real.log T := mul_le_mul_of_nonneg_left hlogs hC₁.le
      _ ≤ C₁/δ := by
        apply (le_div_iff₀ hδ).mpr
        nlinarith
      _ ≤ (C₀+C₁)/δ := div_le_div_of_nonneg_right (by linarith) hδ.le

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalContourRectangles.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

noncomputable def fractionalContourIntegrand (z : ℝ) (F : ℂ → ℂ) (w : ℂ) : ℂ :=
  F w * fractionalPowerKernel z w

theorem fractionalPower_differentiableAt (z : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    DifferentiableAt ℂ (fractionalPowerKernel z) w := by
  change DifferentiableAt ℂ (fun w : ℂ => exp (-(z:ℂ)*log w)) w
  exact ((differentiableAt_const _).mul (Complex.differentiableAt_log hw)).cexp

theorem fractionalContour_rectangles {z η c T ε : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hε : 0 < ε) (hεT : ε < T)
    {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I))) :
    (VIntegral (fractionalContourIntegrand z F) c ε T +
       VIntegral (fractionalContourIntegrand z F) c (-T) (-ε)) -
      (VIntegral (fractionalContourIntegrand z F) (-η) ε T +
       VIntegral (fractionalContourIntegrand z F) (-η) (-T) (-ε)) =
      HIntegral (fractionalContourIntegrand z F) (-η) c T -
      HIntegral (fractionalContourIntegrand z F) (-η) c (-T) +
      HIntegral (fractionalContourIntegrand z F) (-η) c (-ε) -
      HIntegral (fractionalContourIntegrand z F) (-η) c ε := by
  have hηc : -η ≤ c := by linarith
  have hT : 0 < T := lt_trans hε hεT
  have hupper : Rectangle (-(η:ℂ)+(ε:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) ⊆
      Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) := by
    simpa only [Complex.ofReal_neg,sub_eq_add_neg,neg_mul] using
      (RectSubRect (x₀ := -η) (x₁ := -η) (x₂ := c) (x₃ := c)
        (y₀ := -T) (y₁ := ε) (y₂ := T) (y₃ := T)
        le_rfl hηc le_rfl (by linarith) hεT.le le_rfl)
  have hlower : Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)-(ε:ℂ)*I) ⊆
      Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) := by
    simpa only [Complex.ofReal_neg,sub_eq_add_neg,neg_mul] using
      (RectSubRect (x₀ := -η) (x₁ := -η) (x₂ := c) (x₃ := c)
        (y₀ := -T) (y₁ := -T) (y₂ := -ε) (y₃ := T)
        le_rfl hηc le_rfl le_rfl (by linarith) (by linarith))
  have hu : RectangleIntegral (fractionalContourIntegrand z F)
      (-(η:ℂ)+(ε:ℂ)*I) ((c:ℂ)+(T:ℂ)*I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ subset_rfl
    apply (hF.mono hupper).mul
    intro w hw
    apply (fractionalPower_differentiableAt z (Or.inr ?_)).differentiableWithinAt
    have him := (mem_Rect (by simpa using hηc) (by simpa using hεT.le) w).mp hw
    have : ε ≤ w.im := by simpa using him.2.2.1
    linarith
  have hl : RectangleIntegral (fractionalContourIntegrand z F)
      (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)-(ε:ℂ)*I) = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle _ _) _ subset_rfl
    apply (hF.mono hlower).mul
    intro w hw
    apply (fractionalPower_differentiableAt z (Or.inr ?_)).differentiableWithinAt
    have him := (mem_Rect (by simpa using hηc) (by simpa using neg_le_neg hεT.le) w).mp hw
    have : w.im ≤ -ε := by simpa using him.2.2.2
    linarith
  simp only [RectangleIntegral,add_re,sub_re,neg_re,ofReal_re,ofReal_im,
    I_re,I_im,mul_re,mul_im,neg_zero,mul_zero,mul_one,zero_add,
    (add_zero),sub_zero,zero_sub,add_im,sub_im,neg_im] at hu hl
  linear_combination hu + hl

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalHorizontalJump.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory Complex
open scoped Topology

theorem fractionalContour_horizontal_split {z η c R ε : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hcη : c ≤ η) (hR : 2*η < R)
    (hε : ε ≠ 0) (hεη : |ε| < η) {F : ℂ → ℂ}
    (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    HIntegral (fractionalContourIntegrand z F) (-η) c ε =
      (∫ t : ℝ in Ioc 0 η, F (-(t:ℂ)+(ε:ℂ)*I)*fractionalPowerKernel z (-(t:ℂ)+(ε:ℂ)*I)) +
      (∫ t : ℝ in Ioc 0 c, F ((t:ℂ)+(ε:ℂ)*I)*fractionalPowerKernel z ((t:ℂ)+(ε:ℂ)*I)) := by
  have hηc : -η ≤ c := by linarith
  have hpath : Continuous (fun t : ℝ => (t:ℂ)+(ε:ℂ)*I) := by fun_prop
  have hmap (t : ℝ) (ht : t ∈ Icc (-η) c) :
      (t:ℂ)+(ε:ℂ)*I ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall,dist_zero_right]
    have htη : |t| ≤ η := abs_le.mpr ⟨ht.1,ht.2.trans hcη⟩
    calc
      _ ≤ ‖(t:ℂ)‖+‖(ε:ℂ)*I‖ := norm_add_le _ _
      _ = |t|+|ε| := by simp
      _ ≤ R := by linarith
  have hcon : ContinuousOn (fun t : ℝ => fractionalContourIntegrand z F ((t:ℂ)+(ε:ℂ)*I))
      (Icc (-η) c) := by
    apply (hF.comp' hpath.continuousOn hmap).mul
    intro t _
    apply (ContinuousAt.comp (f := fun t : ℝ => (t:ℂ)+(ε:ℂ)*I)
      (fractionalPower_differentiableAt z (Or.inr (by simpa using hε))).continuousAt
      hpath.continuousAt).continuousWithinAt
  have hi := hcon.intervalIntegrable_of_Icc (μ := volume) hηc
  have h0 : (0:ℝ) ∈ uIcc (-η) c := by rw [uIcc_of_le hηc]; exact ⟨by linarith,hc.le⟩
  have his := (IntervalIntegrable.trans_iff h0).mp hi
  rw [HIntegral,←intervalIntegral.integral_add_adjacent_intervals his.1 his.2]
  congr 1
  · have hn := intervalIntegral.integral_comp_neg (fun t : ℝ =>
        fractionalContourIntegrand z F ((t:ℂ)+(ε:ℂ)*I)) (a := 0) (b := η)
    simp only [neg_zero] at hn
    rw [←hn]
    simp only [intervalIntegral.integral_of_le hη.le,Complex.ofReal_neg,
      fractionalContourIntegrand]
  · rw [intervalIntegral.integral_of_le hc.le]
    rfl

theorem fractionalContour_horizontal_jump {z η c R : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hη : 0 < η) (hc : 0 < c) (hcη : c ≤ η)
    (hR : 2*η < R) {F : ℂ → ℂ} (hF : ContinuousOn F (Metric.closedBall 0 R)) :
    Tendsto (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*I)) *
      (HIntegral (fractionalContourIntegrand z F) (-η) c (-ε) -
       HIntegral (fractionalContourIntegrand z F) (-η) c ε))
      (𝓝[>] 0) (𝓝 ((Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))))) := by
  have hp := fractionalPositive_integral hz hz1 hc (lt_of_le_of_lt (by linarith) hR) hF
  have hpu := hp.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hpl := hp.comp hneg
  have hzero := ((hpl.sub hpu).const_mul (1/(2*(Real.pi:ℂ)*I)))
  simp only [sub_self,mul_zero] at hzero
  have hsum := (fractionalCut_jump_integral hz hz1 hη hR hF).add hzero
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
  rw [fractionalContour_horizontal_split hη hc hcη hR (neg_ne_zero.mpr hε.1.ne')
      (by simpa [abs_of_pos hε.1] using hε.2) hF,
    fractionalContour_horizontal_split hη hc hcη hR hε.1.ne'
      (by simpa [abs_of_pos hε.1] using hε.2) hF]
  simp only [Complex.ofReal_neg,Function.comp_apply]
  simp only [sub_eq_add_neg]
  ring_nf

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalVerticalIntegral.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory Complex
open scoped Topology

theorem fractionalContour_vertical_integrable {z x a b : ℝ}
    (hz : 0 ≤ z) (hx : x ≠ 0) {F : ℂ → ℂ}
    (hF : ContinuousOn (fun t : ℝ => F ((x:ℂ)+(t:ℂ)*I)) (Icc a b)) :
    IntegrableOn (fun t : ℝ => fractionalContourIntegrand z F ((x:ℂ)+(t:ℂ)*I)) (Icc a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hK : Measurable (fun t : ℝ => fractionalPowerKernel z ((x:ℂ)+(t:ℂ)*I)) := by
    apply Complex.continuous_exp.measurable.comp
    apply measurable_const.mul
    apply Complex.measurable_log.comp
    fun_prop
  apply (integrableOn_const (C := max C 0 * |x|^(-z)) (s := Icc a b) (μ := volume) (by simp)).mono'
    ((hF.aestronglyMeasurable measurableSet_Icc).mul hK.aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖F _ * fractionalPowerKernel z _‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((hC t ht).trans (le_max_left _ _))
    (fractionalPower_horizontal_bound hz hx) (norm_nonneg _) (le_max_right _ _)

theorem VIntegral_remove_middle_gap {f : ℂ → ℂ} {x T : ℝ} (hT : 0 < T)
    (hf : IntervalIntegrable (fun t : ℝ => f ((x:ℂ)+(t:ℂ)*I)) volume (-T) T) :
    Tendsto (fun ε : ℝ => VIntegral f x ε T + VIntegral f x (-T) (-ε))
      (𝓝[>] 0) (𝓝 (VIntegral f x (-T) T)) := by
  let g : ℝ → ℂ := fun t => f ((x : ℂ) + (t : ℂ) * I)
  let μ : Measure ℝ := volume
  have hab : -T ≤ T := by linarith
  have h0 : (0 : ℝ) ∈ uIcc (-T) T := by
    rw [uIcc_of_le hab]
    exact ⟨by linarith, hT.le⟩
  have hn : uIcc (-T) T ∈ 𝓝 (0 : ℝ) := by
    rw [uIcc_of_le hab]
    exact Icc_mem_nhds (by linarith) hT
  have hg : IntegrableOn g (uIcc (-T) T) μ :=
    (intervalIntegrable_iff' (f := g) (μ := μ) (a := -T) (b := T)).mp hf
  have hu : ContinuousAt (fun ε : ℝ => ∫ t in ε..T, g t ∂μ) (0 : ℝ) :=
    (intervalIntegral.continuousOn_primitive_interval_left hg).continuousAt hn
  have hl : ContinuousAt (fun ε : ℝ => ∫ t in (-T)..ε, g t ∂μ) (0 : ℝ) :=
    (intervalIntegral.continuousOn_primitive_interval hg).continuousAt hn
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : ℝ)
  have hsum : Tendsto (fun ε : ℝ => VIntegral f x ε T + VIntegral f x (-T) (-ε))
      (𝓝 0) (𝓝 (VIntegral f x 0 T + VIntegral f x (-T) 0)) := by
    unfold VIntegral
    exact (hu.tendsto.const_smul I).add ((hl.tendsto.comp hneg).const_smul I)
  have hs : IntervalIntegrable g μ (-T) 0 ∧ IntervalIntegrable g μ 0 T :=
    (IntervalIntegrable.trans_iff (f := g) (μ := μ) h0).mp hf
  have heq : VIntegral f x 0 T + VIntegral f x (-T) 0 = VIntegral f x (-T) T := by
    rw [add_comm]
    unfold VIntegral
    rw [← smul_add, intervalIntegral.integral_add_adjacent_intervals hs.1 hs.2]
  rw [← heq]
  exact hsum.mono_left nhdsWithin_le_nhds

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/FractionalContourShift.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Set MeasureTheory Complex
open scoped Topology

theorem fractionalContourShift_of_integrable {z η c T R : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hη : 0 < η) (hc : 0 < c)
    (hcη : c ≤ η) (hT : 0 < T) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)))
    (hFlocal : ContinuousOn F (Metric.closedBall 0 R))
    (hleft : IntervalIntegrable (fun t : ℝ => fractionalContourIntegrand z F (-(η:ℂ)+(t:ℂ)*I)) volume (-T) T)
    (hright : IntervalIntegrable (fun t : ℝ => fractionalContourIntegrand z F ((c:ℂ)+(t:ℂ)*I)) volume (-T) T) :
    (1/(2*(Real.pi:ℂ)*I)) * VIntegral (fractionalContourIntegrand z F) c (-T) T =
      (1/(2*(Real.pi:ℂ)*I)) *
        (VIntegral (fractionalContourIntegrand z F) (-η) (-T) T +
         HIntegral (fractionalContourIntegrand z F) (-η) c T -
         HIntegral (fractionalContourIntegrand z F) (-η) c (-T)) +
      (Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))) := by
  have hvl := VIntegral_remove_middle_gap (x := -η) hT (by simpa only [ofReal_neg] using hleft)
  have hvr := VIntegral_remove_middle_gap hT hright
  have hlim := (((hvr.sub hvl).sub_const
    (HIntegral (fractionalContourIntegrand z F) (-η) c T -
      HIntegral (fractionalContourIntegrand z F) (-η) c (-T))).const_mul (1/(2*(Real.pi:ℂ)*I)))
  have hj := fractionalContour_horizontal_jump hz hz1 hη hc hcη hR hFlocal
  have he : (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*I)) *
      ((VIntegral (fractionalContourIntegrand z F) c ε T +
        VIntegral (fractionalContourIntegrand z F) c (-T) (-ε)) -
       (VIntegral (fractionalContourIntegrand z F) (-η) ε T +
        VIntegral (fractionalContourIntegrand z F) (-η) (-T) (-ε)) -
       (HIntegral (fractionalContourIntegrand z F) (-η) c T -
        HIntegral (fractionalContourIntegrand z F) (-η) c (-T)))) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => (1/(2*(Real.pi:ℂ)*I)) *
        (HIntegral (fractionalContourIntegrand z F) (-η) c (-ε) -
         HIntegral (fractionalContourIntegrand z F) (-η) c ε)) := by
    filter_upwards [Ioo_mem_nhdsGT hT] with ε hε
    have heq := fractionalContour_rectangles (z := z) hη hc hε.1 hε.2 hF
    rw [heq]
    ring
  have hv := tendsto_nhds_unique hlim (hj.congr' he.symm)
  calc
    _ = (1/(2*(Real.pi:ℂ)*I)) *
          (VIntegral (fractionalContourIntegrand z F) (-η) (-T) T +
           HIntegral (fractionalContourIntegrand z F) (-η) c T -
           HIntegral (fractionalContourIntegrand z F) (-η) c (-T)) +
        (1/(2*(Real.pi:ℂ)*I)) *
          (VIntegral (fractionalContourIntegrand z F) c (-T) T -
           VIntegral (fractionalContourIntegrand z F) (-η) (-T) T -
           (HIntegral (fractionalContourIntegrand z F) (-η) c T -
            HIntegral (fractionalContourIntegrand z F) (-η) c (-T))) := by ring
    _ = _ := by rw [hv]

theorem fractionalContourShift {z η c T R : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) (hη : 0 < η) (hc : 0 < c)
    (hcη : c ≤ η) (hT : 0 < T) (hR : 2*η < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Rectangle (-(η:ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)))
    (hFlocal : ContinuousOn F (Metric.closedBall 0 R)) :
    (1/(2*(Real.pi:ℂ)*I)) * VIntegral (fractionalContourIntegrand z F) c (-T) T =
      (1/(2*(Real.pi:ℂ)*I)) *
        (VIntegral (fractionalContourIntegrand z F) (-η) (-T) T +
         HIntegral (fractionalContourIntegrand z F) (-η) c T -
         HIntegral (fractionalContourIntegrand z F) (-η) c (-T)) +
      (Real.sin (Real.pi*z)/Real.pi) •
        (∫ t : ℝ in Ioc 0 η, (t^(-z):ℝ) • F (-(t:ℂ))) := by
  have hline (x : ℝ) (hx : -η ≤ x ∧ x ≤ c) :
      ContinuousOn (fun t : ℝ => F ((x:ℂ)+(t:ℂ)*I)) (Icc (-T) T) := by
    have hp : Continuous (fun t : ℝ => (x:ℂ)+(t:ℂ)*I) := by fun_prop
    apply hF.continuousOn.comp' hp.continuousOn
    intro t ht
    have hRe : (-(η:ℂ)-(T:ℂ)*I).re ≤ ((c:ℂ)+(T:ℂ)*I).re := by
      simp only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_re,add_zero]
      linarith
    have hIm : (-(η:ℂ)-(T:ℂ)*I).im ≤ ((c:ℂ)+(T:ℂ)*I).im := by
      simp only [sub_im,neg_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,
        zero_add,zero_sub,neg_zero,add_im]
      linarith
    apply (mem_Rect hRe hIm _).mpr
    simpa only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_re,add_zero,sub_im,neg_im,mul_im,mul_one,zero_add,zero_sub,neg_zero,add_im]
      using And.intro hx.1 (And.intro hx.2 (And.intro ht.1 ht.2))
  have hleft : IntervalIntegrable
      (fun t : ℝ => fractionalContourIntegrand z F ((-η:ℝ)+(t:ℂ)*I)) volume (-T) T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T ≤ T)).mpr
    exact fractionalContour_vertical_integrable hz (neg_ne_zero.mpr hη.ne')
      (hline (-η) ⟨le_rfl,by linarith⟩)
  have hright : IntervalIntegrable
      (fun t : ℝ => fractionalContourIntegrand z F ((c:ℂ)+(t:ℂ)*I)) volume (-T) T := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -T ≤ T)).mpr
    exact fractionalContour_vertical_integrable hz hc.ne' (hline c ⟨by linarith,le_rfl⟩)
  apply fractionalContourShift_of_integrable hz hz1 hη hc hcη hT hR hF hFlocal
  · simpa only [Complex.ofReal_neg] using hleft
  · exact hright

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszKernel.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Filter
open scoped Topology

noncomputable def squarefreeRieszKernel (z L : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  squarefreeAnalyticFactor z (1+w) * exp ((z:ℂ)*f (1+w)) * exp ((L:ℂ)*w) /
    ((1+w)*(2+w))

theorem squarefreeRieszKernel_factorization (z L : ℝ) (f : ℂ → ℂ) (w : ℂ) :
    fractionalContourIntegrand z (squarefreeRieszKernel z L f) w =
      squarefreeContourSeries z f (1+w) * exp ((L:ℂ)*w) / ((1+w)*(2+w)) := by
  simp only [fractionalContourIntegrand,squarefreeRieszKernel,fractionalPowerKernel,
    squarefreeContourSeries,add_sub_cancel_left,mul_sub,Complex.exp_sub,Complex.exp_neg,neg_mul]
  ring

theorem squarefreeRieszKernel_analyticAt {z L : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {f : ℂ → ℂ} {w : ℂ} (hf : AnalyticAt ℂ f (1+w)) (hw : 1/2 < (1+w).re) :
    AnalyticAt ℂ (squarefreeRieszKernel z L f) w := by
  have hw1 : (1+w) ≠ 0 := by
    intro h
    rw [h] at hw
    norm_num at hw
  have hw2 : (2+w) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num at he
    simp only [add_re,one_re] at hw
    linarith
  have ha : AnalyticAt ℂ (fun w : ℂ => 1+w) w := analyticAt_const.add analyticAt_id
  have hb : AnalyticAt ℂ (fun w : ℂ => 2+w) w := analyticAt_const.add analyticAt_id
  have hG := (squarefreeAnalyticFactor_analyticOnNhd hz hz1 (1+w) hw).comp ha
  have hlog := hf.comp ha
  exact (((hG.mul (analyticAt_const.mul hlog).cexp').mul
    (analyticAt_const.mul analyticAt_id).cexp').div (ha.mul hb) (mul_ne_zero hw1 hw2))

theorem squarefreeRieszKernel_norm {z L : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hw : w ≠ 0) (hf : exp (f (1+w)) = zetaPoleFactor (1+w)) :
    ‖fractionalContourIntegrand z (squarefreeRieszKernel z L f) w‖ =
      ‖squarefreeAnalyticFactor z (1+w)‖ * ‖riemannZeta (1+w)‖^z *
        Real.exp (L*w.re) / (‖1+w‖*‖2+w‖) := by
  have hw1 : (1+w) ≠ 1 := by intro h; apply hw; linear_combination h
  rw [squarefreeRieszKernel_factorization,norm_div,norm_mul,
    squarefreeContourSeries_norm hw1 hf,norm_mul,Complex.norm_exp]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem squarefreeRieszKernel_local {z L : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f 1) (h0 : f 1 = 0)
    (he : (fun s => exp (f s)) =ᶠ[𝓝 1] zetaPoleFactor) :
    (fun w => squarefreeRieszKernel z L f w) =ᶠ[𝓝 0]
      (fun w => exp ((L:ℂ)*w) * (squarefreeSingularFactor z (1+w)/(2+w))) := by
  have hshift : Tendsto (fun w : ℂ => 1+w) (𝓝 0) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add tendsto_id : Tendsto (fun w : ℂ => 1+w) (𝓝 0) (𝓝 (1+(0:ℂ))))
  filter_upwards [(normalized_log_eq_principal_near hf h0 he).comp_tendsto hshift] with w hw
  change f (1+w) = log (zetaPoleFactor (1+w)) at hw
  simp only [squarefreeRieszKernel,squarefreeSingularFactor,hw,div_eq_mul_inv,mul_inv_rev]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/RieszContourBounds.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set MeasureTheory

theorem squarefreeRieszKernel_bound {z L C B : ℝ} (hz : 0 ≤ z)
    {f : ℂ → ℂ} {w : ℂ} (hw : w ≠ 0) (hs : 1/2 ≤ (1+w).re)
    (hf : exp (f (1+w)) = zetaPoleFactor (1+w))
    (hG : ‖squarefreeAnalyticFactor z (1+w)‖ ≤ C)
    (hζ : ‖riemannZeta (1+w)‖ ≤ B) :
    ‖fractionalContourIntegrand z (squarefreeRieszKernel z L f) w‖ ≤
      5*C*B^z*Real.exp (L*w.re)/(1+w.im^2) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hG
  have hB : 0 ≤ B := (norm_nonneg _).trans hζ
  have hden : 1/(‖1+w‖*‖2+w‖) ≤ 5/(1+w.im^2) := by
    simpa only [show (1:ℂ)+w+1 = 2+w by ring,add_im,one_im,zero_add] using
      rieszDenominator_inv_bound hs
  rw [squarefreeRieszKernel_norm hw hf,div_eq_mul_inv]
  calc
    _ ≤ (C*B^z*Real.exp (L*w.re))*(5/(1+w.im^2)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul hG (Real.rpow_le_rpow (norm_nonneg _) hζ hz)
            (Real.rpow_nonneg (norm_nonneg _) _) hC) (Real.exp_pos _).le
      · simpa only [one_div] using hden
      · positivity
      · positivity
    _ = _ := by ring

theorem verticalIntegral_bound_by_cauchy {f : ℂ → ℂ} {σ T D : ℝ}
    (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hf : ∀ t ∈ Ioc (-T) T, ‖f ((σ:ℂ)+(t:ℂ)*I)‖ ≤ D/(1+t^2)) :
    ‖VIntegral f σ (-T) T‖ ≤ D*Real.pi := by
  have hi : Integrable (fun t : ℝ => D/(1+t^2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul D
  rw [VIntegral,norm_smul,Complex.norm_I,one_mul,
    intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  calc
    _ ≤ ∫ t : ℝ in Ioc (-T) T, D/(1+t^2) := by
      apply norm_integral_le_of_norm_le hi.restrict
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hf t ht
    _ ≤ ∫ t : ℝ, D/(1+t^2) := by
      apply setIntegral_le_integral hi
      filter_upwards with t
      positivity
    _ = D*Real.pi := by
      simp only [div_eq_mul_inv,integral_const_mul,integral_univ_inv_one_add_sq]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszLeftBound.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set MeasureTheory

theorem squarefreeRiesz_left_bound {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ A C G : ℝ, A ∈ Ioc 0 (1/2) ∧ 0 < C ∧ 0 < G ∧
      ∀ (δ T L : ℝ) (f : ℂ → ℂ), 0 < δ → δ ≤ 1/4 → 4 ≤ T → δ ≤ A/Real.log T →
      (∀ t ∈ Icc (-T) T, exp (f (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I))) =
        zetaPoleFactor (1+(((-δ:ℝ):ℂ)+(t:ℂ)*I))) →
      ‖VIntegral (fractionalContourIntegrand z (squarefreeRieszKernel z L f)) (-δ) (-T) T‖ ≤
        (5*G*(C/δ)^z*Real.exp (-(L*δ)))*Real.pi := by
  obtain ⟨A,C,hA,hC,hζ⟩ := zeta_left_contour_bound
  obtain ⟨G,hG,hGb⟩ := squarefreeAnalyticFactor_uniform_bound hz hz1 (by norm_num : (1/2:ℝ) < 3/4)
  refine ⟨A,C,G,hA,hC,hG,?_⟩
  intro δ T L f hδ hδ4 hT hδA hf
  apply verticalIntegral_bound_by_cauchy (by linarith : 0 ≤ T) (by positivity)
  intro t ht
  let w : ℂ := ((-δ:ℝ):ℂ)+(t:ℂ)*I
  have hw : w ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [w,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
      sub_zero,add_zero,zero_re] at hr
    linarith
  have hsr : (3/4:ℝ) ≤ (1+w).re := by
    simp only [w,add_re,one_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
      zero_mul,sub_zero,add_zero]
    linarith
  have hζw : ‖riemannZeta (1+w)‖ ≤ C/δ := by
    have htT : |t| ≤ T := abs_le.mpr ⟨ht.1.le,ht.2⟩
    have h := hζ δ T hδ hδ4 hT hδA t htT
    have heq : (1:ℂ)+w = ((1-δ:ℝ):ℂ)+(t:ℂ)*I := by
      simp only [w,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]
      ring
    rw [heq]
    exact h
  have he := squarefreeRieszKernel_bound (L := L) hz hw (by linarith : (1/2:ℝ) ≤ (1+w).re)
    (hf t ⟨ht.1.le,ht.2⟩) (hGb (1+w) hsr) hζw
  simpa only [w,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
    sub_zero,add_zero,add_im,mul_im,mul_one,zero_add,mul_neg] using he

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaContourRegion.lean
Apache License 2.0.
-/

namespace OAI


namespace JointDickman
open Set

noncomputable def zetaContourWidth (A T : ℝ) : ℝ := A/(1+Real.log (T+3))^9

theorem zeta_contour_zero_free : ∃ A : ℝ, 0 < A ∧ A ≤ 1/4 ∧
    ∀ T : ℝ, 0 ≤ T → 0 < zetaContourWidth A T ∧ zetaContourWidth A T ≤ 1/4 ∧
      ∀ s : ℂ, 1-zetaContourWidth A T ≤ s.re → |s.im| ≤ T → riemannZeta s ≠ 0 := by
  obtain ⟨σ₀,hσ₀,hsmall⟩ := ZetaNoZerosInBox 3
  obtain ⟨A₀,hA₀,hlarge⟩ := ZetaZeroFree9
  let A := min (1/4:ℝ) (min (1-σ₀) A₀)
  have hA : 0 < A := lt_min (by norm_num) (lt_min (by linarith) hA₀.1)
  have hA4 : A ≤ 1/4 := min_le_left _ _
  have hAσ : A ≤ 1-σ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hAA : A ≤ A₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨A,hA,hA4,fun T hT => ?_⟩
  have hlog : 0 < Real.log (T+3) := Real.log_pos (by linarith)
  have hd : 0 < (1+Real.log (T+3))^9 := by positivity
  have hd1 : 1 ≤ (1+Real.log (T+3))^9 := one_le_pow₀ (by linarith)
  have hwA : zetaContourWidth A T ≤ A := by
    unfold zetaContourWidth
    exact div_le_self hA.le hd1
  refine ⟨div_pos hA hd,hwA.trans hA4,fun s hs ht => ?_⟩
  have hs0 : σ₀ ≤ s.re := by linarith
  have heq : (s.re:ℂ)+(s.im:ℂ)*Complex.I = s := Complex.re_add_im s
  rcases le_or_gt |s.im| 3 with ht3 | ht3
  · rw [←heq]
    exact hsmall s.im ht3 s.re hs0
  · rcases lt_or_ge s.re 1 with hs1 | hs1
    · have hltlog : 0 < Real.log |s.im| := Real.log_pos (by linarith)
      have hl : Real.log |s.im| ≤ 1+Real.log (T+3) := by
        have hh := Real.log_le_log (by positivity : 0 < |s.im|) (show |s.im| ≤ T+3 by linarith)
        linarith
      have hwidth : zetaContourWidth A T ≤ A₀/(Real.log |s.im|)^9 := by
        unfold zetaContourWidth
        exact div_le_div₀ hA₀.1.le hAA (by positivity) (pow_le_pow_left₀ hltlog.le hl 9)
      rw [←heq]
      apply hlarge s.re s.im ht3
      constructor
      · simpa only [show (9:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast] using
          (show 1-A₀/(Real.log |s.im|)^9 ≤ s.re by linarith)
      · exact hs1
    · rcases hs1.eq_or_lt with hs1 | hs1
      · rw [←heq,←hs1]
        exact ZetaNoZerosOn1Line s.im
      · exact riemannZeta_ne_zero_of_one_lt_re hs1

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaRectangleLog.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set

def zetaOpenRectangle (δ T : ℝ) : Set ℂ :=
  (Complex.re ⁻¹' Ioo (1-δ) 2) ∩ (Complex.im ⁻¹' Ioo (-T) T)

theorem zetaOpenRectangle_isOpen (δ T : ℝ) : IsOpen (zetaOpenRectangle δ T) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem zetaOpenRectangle_convex (δ T : ℝ) : Convex ℝ (zetaOpenRectangle δ T) :=
  ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)

theorem zetaOpenRectangle_one {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T) :
    (1:ℂ) ∈ zetaOpenRectangle δ T := by
  change ((1:ℝ) ∈ Ioo (1-δ) 2) ∧ (0:ℝ) ∈ Ioo (-T) T
  constructor <;> constructor <;> linarith

theorem zeta_rectangle_log : ∃ A : ℝ, 0 < A ∧ A ≤ 1/4 ∧ ∀ T : ℝ, 0 < T →
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (zetaOpenRectangle (zetaContourWidth A T) T) ∧
      f 1 = 0 ∧ ∀ s ∈ zetaOpenRectangle (zetaContourWidth A T) T,
        Complex.exp (f s) = zetaPoleFactor s := by
  obtain ⟨A,hA,hA4,hzero⟩ := zeta_contour_zero_free
  refine ⟨A,hA,hA4,fun T hT => ?_⟩
  obtain ⟨hδ,_,hzeta⟩ := hzero T hT.le
  have h1 := zetaOpenRectangle_one hδ hT
  let : ContractibleSpace (zetaOpenRectangle (zetaContourWidth A T) T) :=
    (zetaOpenRectangle_convex _ _).contractibleSpace ⟨1,h1⟩
  have hsimp : IsSimplyConnected (zetaOpenRectangle (zetaContourWidth A T) T) := by
    change SimplyConnectedSpace _
    infer_instance
  apply exists_zetaPoleLog hsimp (zetaOpenRectangle_isOpen _ _) h1
  intro s hs _
  exact hzeta s hs.1.1.le (abs_le.mpr ⟨hs.2.1.le,hs.2.2.le⟩)

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeContourIdentification.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Set Filter
open scoped Topology

theorem squarefreeContourSeries_eq_LSeries_on_right {z δ T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : 0 < δ) (hT : 0 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ T)) (hf1 : f 1 = 0)
    (he : ∀ s ∈ zetaOpenRectangle δ T, Complex.exp (f s) = zetaPoleFactor s) :
    ∀ s ∈ zetaOpenRectangle 0 T,
      squarefreeContourSeries z f s = LSeries (fun n => (squarefreeWeight z n:ℂ)) s := by
  have h1 := zetaOpenRectangle_one hδ hT
  have hlocal := normalized_log_eq_principal_near (hf 1 h1).continuousAt hf1
    (Filter.eventuallyEq_of_mem ((zetaOpenRectangle_isOpen δ T).mem_nhds h1) he)
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let d := min ε 1 / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdε : d < ε := by dsimp [d]; have := min_le_left ε 1; linarith
  have hd1 : d < 1 := by dsimp [d]; have := min_le_right ε 1; linarith
  have hw : ((1+d:ℝ):ℂ) ∈ zetaOpenRectangle 0 T := by
    change (1+d ∈ Ioo (1-0) 2) ∧ (0:ℝ) ∈ Ioo (-T) T
    constructor <;> constructor <;> linarith
  have hsub : zetaOpenRectangle 0 T ⊆ zetaOpenRectangle δ T := by
    intro s hs
    exact ⟨⟨by have := hs.1.1; linarith,hs.1.2⟩,hs.2⟩
  have hbase : f ((1+d:ℝ):ℂ) = primeZetaPoleLog ((1+d:ℝ):ℂ) := by
    rw [primeZetaPoleLog_real (by linarith : 1 < 1+d)]
    apply hball
    rw [dist_eq_norm]
    have heq : (((1+d:ℝ):ℂ)-1) = (d:ℂ) := by push_cast; ring
    rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
    exact hdε
  let : ContractibleSpace (zetaOpenRectangle 0 T) :=
    (zetaOpenRectangle_convex 0 T).contractibleSpace ⟨_,hw⟩
  have hsim : IsSimplyConnected (zetaOpenRectangle 0 T) := by
    change SimplyConnectedSpace _
    infer_instance
  have hg : AnalyticOnNhd ℂ primeZetaPoleLog (zetaOpenRectangle 0 T) := by
    intro s hs
    exact primeZetaPoleLog_analyticAt (by simpa only [sub_zero] using hs.1.1)
  have hsame := analytic_log_unique (zetaOpenRectangle_isOpen 0 T)
    hsim.isPathConnected.isConnected.isPreconnected (hf.mono hsub) hg
    (fun s hs => (he s (hsub hs)).trans (primeZetaPoleLog_exp
      (by simpa only [sub_zero] using hs.1.1)).symm) hw hbase
  intro s hs
  rw [squarefreeContourSeries,hsame hs,primeZetaPoleLog,add_sub_cancel_right]
  exact (squarefreeDirichletSeries_factorization hz hz1
    (by simpa only [sub_zero] using hs.1.1)).symm

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszContourGeometry.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem squarefreeRieszKernel_analytic_on_shifted_rectangle {z L δ T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hδ : δ ≤ 1/4)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T)))
    {w : ℂ} (hw : 1+w ∈ zetaOpenRectangle δ (2*T)) :
    AnalyticAt ℂ (squarefreeRieszKernel z L f) w := by
  apply squarefreeRieszKernel_analyticAt hz hz1 (hf (1+w) hw)
  have hs : 1-δ < (1+w).re := hw.1.1
  linarith

theorem squarefreeRieszKernel_contour_regular {z L δ c T : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (_hδ : 0 < δ) (hδ4 : δ ≤ 1/4)
    (hc : 0 < c) (hcδ : c ≤ δ/4) (hT : 1 < T)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (zetaOpenRectangle δ (2*T))) :
    DifferentiableOn ℂ (squarefreeRieszKernel z L f)
      (Rectangle (-((δ/4:ℝ):ℂ)-(T:ℂ)*I) ((c:ℂ)+(T:ℂ)*I)) ∧
    ContinuousOn (squarefreeRieszKernel z L f) (Metric.closedBall 0 (3*δ/4)) := by
  constructor
  · intro w hw
    apply (squarefreeRieszKernel_analytic_on_shifted_rectangle hz hz1 hδ4 hf ?_).differentiableAt.differentiableWithinAt
    have hre : (-((δ/4:ℝ):ℂ)-(T:ℂ)*I).re ≤ ((c:ℂ)+(T:ℂ)*I).re := by
      simp only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,
        sub_zero,add_re,add_zero]
      linarith
    have him : (-((δ/4:ℝ):ℂ)-(T:ℂ)*I).im ≤ ((c:ℂ)+(T:ℂ)*I).im := by
      simp only [sub_im,neg_im,ofReal_im,mul_im,ofReal_re,I_re,I_im,mul_one,mul_zero,
        zero_add,zero_sub,neg_zero,add_im]
      linarith
    have hmem := (mem_Rect hre him w).mp hw
    simp only [sub_re,neg_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,
      sub_zero,add_re,add_zero,sub_im,neg_im,mul_im,mul_one,zero_add,zero_sub,neg_zero,add_im] at hmem
    change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧ (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
    simp only [add_re,one_re,add_im,one_im,zero_add]
    constructor <;> constructor <;> linarith [hmem.1,hmem.2.1,hmem.2.2.1,hmem.2.2.2]
  · intro w hw
    apply (squarefreeRieszKernel_analytic_on_shifted_rectangle hz hz1 hδ4 hf ?_).continuousAt.continuousWithinAt
    have hn : ‖w‖ ≤ 3*δ/4 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have hre := Complex.abs_re_le_norm w
    have him := Complex.abs_im_le_norm w
    have hr := abs_le.mp (hre.trans hn)
    have hi := abs_le.mp (him.trans hn)
    change (1-δ < (1+w).re ∧ (1+w).re < 2) ∧ (-(2*T) < (1+w).im ∧ (1+w).im < 2*T)
    simp only [add_re,one_re,add_im,one_im,zero_add]
    constructor <;> constructor <;> linarith [hr.1,hr.2,hi.1,hi.2]

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaRectanglePrincipal.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex Set

theorem zeta_rectangle_principal_local : ∃ r : ℝ, 0 < r ∧
    ∀ {δ T : ℝ}, 0 < δ → 0 < T → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (zetaOpenRectangle δ T) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s) →
      ∀ s ∈ Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T,
        f s = log (zetaPoleFactor s) := by
  have hopen : IsOpen (zetaPoleFactor ⁻¹' slitPlane) :=
    isOpen_slitPlane.preimage zetaPoleFactor_differentiable.continuous
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds
    (show (1:ℂ) ∈ zetaPoleFactor ⁻¹' slitPlane by
      simpa only [mem_preimage,zetaPoleFactor_one] using one_mem_slitPlane))
  refine ⟨r,hr,?_⟩
  intro δ T hδ hT f hf hf1 he s hs
  let U := Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T
  have hU : IsOpen U := Metric.isOpen_ball.inter (zetaOpenRectangle_isOpen δ T)
  have hconv : Convex ℝ U := (convex_ball (1:ℂ) r).inter (zetaOpenRectangle_convex δ T)
  have h1 : (1:ℂ) ∈ U := ⟨Metric.mem_ball_self hr,zetaOpenRectangle_one hδ hT⟩
  have hg : AnalyticOnNhd ℂ (fun s => log (zetaPoleFactor s)) U := by
    intro s hs
    exact (zetaPoleFactor_differentiable.analyticAt s).clog (hsub hs.1)
  have hh := analytic_log_unique hU hconv.isPreconnected
    (hf.mono inter_subset_right) hg
    (fun s hs => (he s hs.2).trans (Complex.exp_log (slitPlane_ne_zero (hsub hs.1))).symm)
    h1 (by simp only [hf1,zetaPoleFactor_one,log_one])
  exact hh hs

theorem squarefreeRieszKernel_local_uniform : ∃ r : ℝ, 0 < r ∧
    ∀ {δ T : ℝ}, 0 < δ → 0 < T → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (zetaOpenRectangle δ T) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s) →
      ∀ (z L : ℝ) (w : ℂ), 1+w ∈ Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T →
        squarefreeRieszKernel z L f w =
          exp ((L:ℂ)*w)*squarefreeRieszSingularFactor z (1+w) := by
  obtain ⟨r,hr,hprincipal⟩ := zeta_rectangle_principal_local
  refine ⟨r,hr,?_⟩
  intro δ T hδ hT f hf hf1 he z L w hw
  have h := hprincipal hδ hT hf hf1 he (1+w) hw
  simp only [squarefreeRieszKernel,squarefreeRieszSingularFactor,squarefreeSingularFactor,h]
  have heq : (1:ℂ)+w+1 = 2+w := by ring
  rw [heq]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/SquarefreeRieszCutIdentification.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Complex MeasureTheory Set

theorem squarefreeRiesz_cut_identification : ∃ r : ℝ, 0 < r ∧
    ∀ {δ T : ℝ}, 0 < δ → 0 < T → δ/4 < r → ∀ {f : ℂ → ℂ},
      AnalyticOnNhd ℂ f (zetaOpenRectangle δ T) → f 1 = 0 →
      (∀ s ∈ zetaOpenRectangle δ T, exp (f s) = zetaPoleFactor s) →
      ∀ z L : ℝ,
        ((Real.sin (Real.pi*z)/Real.pi) •
          (∫ t : ℝ in Ioc 0 (δ/4), (t^(-z):ℝ) • squarefreeRieszKernel z L f (-(t:ℂ)))).re =
        squarefreeRieszLocalHankel z (δ/4) L := by
  obtain ⟨r,hr,hlocal⟩ := squarefreeRieszKernel_local_uniform
  refine ⟨r,hr,?_⟩
  intro δ T hδ hT hδr f hf hf1 he z L
  unfold squarefreeRieszLocalHankel
  apply congrArg (fun value : ℂ => ((Real.sin (Real.pi*z)/Real.pi) • value).re)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have htδ : t < δ := by linarith [ht.2]
  have hs : 1+(-(t:ℂ)) ∈ Metric.ball (1:ℂ) r ∩ zetaOpenRectangle δ T := by
    constructor
    · rw [Metric.mem_ball,dist_eq_norm]
      have heq : (1:ℂ)+(-(t:ℂ))-1 = -(t:ℂ) := by ring
      rw [heq,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0]
      exact ht.2.trans_lt hδr
    · simp only [zetaOpenRectangle,mem_inter_iff,mem_preimage,add_re,one_re,neg_re,
        ofReal_re,add_im,one_im,neg_im,ofReal_im,neg_zero,add_zero]
      constructor <;> constructor <;> linarith
  rw [hlocal hδ hT hf hf1 he z L (-(t:ℂ)) hs]
  have hexp : exp ((L:ℂ)*(-(t:ℂ))) = (Real.exp (-(L*t)):ℂ) := by
    rw [show (L:ℂ)*(-(t:ℂ)) = (-(L*t):ℝ) by push_cast; ring,Complex.ofReal_exp]
  rw [hexp]
  simp only [Complex.real_smul,Complex.ofReal_mul,sub_eq_add_neg]
  ring

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/ZetaPerronScale.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman

noncomputable def perronScaleWidth (A q : ℝ) : ℝ :=
  zetaContourWidth A (Real.exp q) / 4

theorem perronScale_log_bound {q : ℝ} (hq : 2 ≤ q) :
    1+Real.log (Real.exp q+3) ≤ 2*q := by
  have he : 3 ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hlog : Real.log (Real.exp q+3) ≤ q+1 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add]
    nlinarith
  linarith

theorem perronScaleWidth_pos {A q : ℝ} (hA : 0 < A) : 0 < perronScaleWidth A q := by
  have hlog : 0 < Real.log (Real.exp q+3) := Real.log_pos (by linarith [Real.exp_pos q])
  unfold perronScaleWidth zetaContourWidth
  positivity

theorem perronScaleWidth_mul_lower {A q : ℝ} (hA : 0 < A) (hq : 2 ≤ q) :
    A/2048*q ≤ q^10*perronScaleWidth A q := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log (Real.exp q+3) := Real.log_pos (by linarith [Real.exp_pos q])
  have hD : 0 < (1+Real.log (Real.exp q+3))^9 := by positivity
  have hDle := pow_le_pow_left₀ (by linarith : 0 ≤ 1+Real.log (Real.exp q+3))
    (perronScale_log_bound hq) 9
  have hw : A/(4*(2*q)^9) ≤ perronScaleWidth A q := by
    unfold perronScaleWidth zetaContourWidth
    rw [div_div]
    apply div_le_div_of_nonneg_left hA.le (mul_pos hD (by norm_num))
    nlinarith
  calc
    A/2048*q = q^10*(A/(4*(2*q)^9)) := by
      field_simp
      ring
    _ ≤ q^10*perronScaleWidth A q := mul_le_mul_of_nonneg_left hw (pow_nonneg hq0.le _)

theorem perronScale_right_le_width {A q : ℝ} (hA : 0 < A)
    (hq : 2 ≤ q) (hqA : 2048/A ≤ q) :
    1/q^10 ≤ perronScaleWidth A q := by
  have hq0 : 0 < q := by linarith
  apply (div_le_iff₀ (pow_pos hq0 10)).mpr
  have hAq : 2048 ≤ q*A := (div_le_iff₀ hA).mp hqA
  have hlower := perronScaleWidth_mul_lower hA hq
  nlinarith

theorem perronScaleWidth_upper {A q : ℝ} (hA : 0 ≤ A) (hq : 2 ≤ q) :
    perronScaleWidth A q ≤ A/(4*q) := by
  have hq0 : 0 < q := by linarith
  have hlog : q ≤ Real.log (Real.exp q+3) := by
    have h := Real.log_le_log (Real.exp_pos q) (show Real.exp q ≤ Real.exp q+3 by linarith)
    simpa only [Real.log_exp] using h
  have hbase : 1 ≤ 1+Real.log (Real.exp q+3) := by linarith
  have hpow := le_self_pow₀ hbase (by norm_num : (9:ℕ) ≠ 0)
  unfold perronScaleWidth zetaContourWidth
  rw [div_div]
  apply div_le_div_of_nonneg_left hA (mul_pos (by norm_num) hq0)
  nlinarith

end JointDickman

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/JointDickman/Analysis/PerronLeftDecay.lean
Apache License 2.0.
-/

namespace OAI

namespace JointDickman
open Filter Asymptotics
open scoped Topology

theorem fractional_ratio_power_bound {z C δ : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hC : 0 ≤ C) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (C/δ)^z ≤ (1+C)/δ := by
  by_cases h : C/δ ≤ 1
  · calc
      _ ≤ 1 := Real.rpow_le_one (div_nonneg hC hδ.le) h hz
      _ ≤ (1+C)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  · calc
      _ ≤ C/δ := Real.rpow_le_self_of_one_le (le_of_not_ge h) hz1
      _ ≤ (1+C)/δ := div_le_div_of_nonneg_right (by linarith) hδ.le

theorem perronScaleWidth_inverse_bound {A q : ℝ} (hA : 0 < A) (hq : 2 ≤ q) :
    1/perronScaleWidth A q ≤ (2048/A)*q^9 := by
  have hq0 : 0 < q := by linarith
  have hlow : A/2048 ≤ q^9*perronScaleWidth A q := by
    apply (mul_le_mul_iff_right₀ hq0).mp
    calc
      q*(A/2048) = (A/2048)*q := by ring
      _ ≤ q^10*perronScaleWidth A q := perronScaleWidth_mul_lower hA hq
      _ = q*(q^9*perronScaleWidth A q) := by ring
  apply (div_le_iff₀ (perronScaleWidth_pos hA)).mpr
  calc
    1 = (2048/A)*(A/2048) := by field_simp
    _ ≤ (2048/A)*(q^9*perronScaleWidth A q) :=
      mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = _ := by ring

theorem power9_exp_decay {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun q : ℝ => q^9*Real.exp (-a*q)) =o[atTop] (fun q => q^b) := by
  have h := (isBigO_refl (fun q : ℝ => q^(9:ℝ)) atTop).mul_isLittleO
    (isLittleO_exp_neg_mul_rpow_atTop ha (b-9))
  apply h.congr'
  · exact Eventually.of_forall (fun q => by
      change q^(9:ℝ)*Real.exp (-a*q) = q^9*Real.exp (-a*q)
      rw [Real.rpow_ofNat])
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q hq
    rw [←Real.rpow_add hq]
    congr 1
    ring

theorem perronScale_left_scalar_decay {z C A : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hC : 0 ≤ C) (hA : 0 < A) (b : ℝ) :
    (fun q : ℝ => (C/perronScaleWidth A q)^z *
      Real.exp (-(q^10*perronScaleWidth A q))) =o[atTop] (fun q => q^b) := by
  apply IsBigO.trans_isLittleO (g := fun q : ℝ => q^9*Real.exp (-(A/2048)*q)) _
    (power9_exp_decay (div_pos hA (by norm_num)) b)
  refine isBigO_iff.mpr ⟨(1+C)*(2048/A),?_⟩
  filter_upwards [eventually_ge_atTop (max 2 A)] with q hq
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hqA : A ≤ q := (le_max_right _ _).trans hq
  have hq0 : 0 < q := by linarith
  have hη := perronScaleWidth_pos hA (q := q)
  have hη1 : perronScaleWidth A q ≤ 1 := by
    apply (perronScaleWidth_upper hA.le hq2).trans
    apply (div_le_iff₀ (by positivity : 0 < 4*q)).mpr
    linarith
  have hp : (C/perronScaleWidth A q)^z ≤ (1+C)*(2048/A)*q^9 := by
    calc
      _ ≤ (1+C)/perronScaleWidth A q := fractional_ratio_power_bound hz hz1 hC hη hη1
      _ = (1+C)*(1/perronScaleWidth A q) := by ring
      _ ≤ (1+C)*((2048/A)*q^9) :=
        mul_le_mul_of_nonneg_left (perronScaleWidth_inverse_bound hA hq2) (by linarith)
      _ = _ := by ring
  have he : Real.exp (-(q^10*perronScaleWidth A q)) ≤ Real.exp (-(A/2048)*q) := by
    apply Real.exp_le_exp.mpr
    have h := perronScaleWidth_mul_lower hA hq2
    nlinarith
  have hl : 0 ≤ (C/perronScaleWidth A q)^z*Real.exp (-(q^10*perronScaleWidth A q)) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hC hη.le) _) (Real.exp_pos _).le
  have hr : 0 ≤ q^9*Real.exp (-(A/2048)*q) := by positivity
  rw [Real.norm_eq_abs,abs_of_nonneg hl,Real.norm_eq_abs,abs_of_nonneg hr]
  calc
    _ ≤ ((1+C)*(2048/A)*q^9)*Real.exp (-(A/2048)*q) :=
      mul_le_mul hp he (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

end JointDickman

end OAI

end
