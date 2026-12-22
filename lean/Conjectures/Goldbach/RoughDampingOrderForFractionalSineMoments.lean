import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- Compare the exponential differences at two positive scales.
   Convexity gives the estimate for the linear factor. Author 郎海成. -/
namespace DampMono
open Real

private theorem linear_factor (c t u : ℝ) (ht : 0 < t) (htu : t ≤ u) :
    t * (1 - exp (c/t)) ≤ u * (1 - exp (c/u)) := by
  have hu := ht.trans_le htu
  have h : exp (t/u * (c/t) + (1-t/u) * 0) ≤
      t/u * exp (c/t) + (1-t/u) * exp 0 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (div_nonneg ht.le hu.le)
      (sub_nonneg.mpr ((div_le_one hu).mpr htu)) (by ring)
  rw [mul_zero,add_zero,mul_comm (t/u),div_mul_div_cancel₀ (ne_of_gt ht),exp_zero,mul_one] at h
  have bound : t/u * (1 - exp (c/t)) ≤ 1 - exp (c/u) := by linarith only [h]
  have lifted := mul_le_mul_of_nonneg_left bound hu.le
  rw [← mul_assoc,mul_div_cancel₀ _ (ne_of_gt hu)] at lifted
  exact lifted

private theorem factor (d a b y t : ℝ) (ht : 0 < t) :
    t^d * (exp (-a*y/t) - exp (-b*y/t)) =
      t^(d-1) * exp (-a*y/t) * (t * (1 - exp (-((b-a)*y)/t))) := by
  have e : -b*y/t = -a*y/t + -((b-a)*y)/t := by ring
  have f : t^(d-1) * t = t^d := by
    rw [rpow_sub_one (ne_of_gt ht),div_mul_cancel₀ _ (ne_of_gt ht)]
  rw [← f,e,exp_add]
  ring

theorem mono (d : ℝ) (hd : 1 < d) :
    ∀ (a b y t u : ℝ), 0 ≤ a → a ≤ b → 0 < y → 0 < t → t ≤ u →
      t^d * (Real.exp (-a*y/t) - Real.exp (-b*y/t)) ≤
      u^d * (Real.exp (-a*y/u) - Real.exp (-b*y/u)) := by
  intro a b y t u ha hab hy ht htu
  have hu := ht.trans_le htu
  rw [factor d a b y t ht,factor d a b y u hu]
  have le : exp (-a*y/t) ≤ exp (-a*y/u) := by
    rw [exp_le_exp,neg_mul,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (mul_nonneg ha hy.le) ht htu
  have pos : 0 ≤ t * (1 - exp (-((b-a)*y)/t)) := by
    apply mul_nonneg ht.le
    rw [sub_nonneg,exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hab) hy.le)) ht.le
  have pref := mul_le_mul (rpow_le_rpow ht.le htu (sub_nonneg.mpr hd.le)) le
    (exp_pos _).le (rpow_nonneg hu.le _)
  exact mul_le_mul pref (linear_factor _ t u ht htu) pos
    (mul_nonneg (rpow_nonneg hu.le _) (exp_pos _).le)

end DampMono

/- Fractional sine moments normalized to a common frequency.
   Author 郎海成. -/
noncomputable section
namespace FracMoment
open Set MeasureTheory

private def base (d x : ℝ) := (1 - Real.cos x) / x^(1+d)
private def kernel (d r t y : ℝ) := t^d * Real.exp (-r*y/t) * base d y
private def raw (d r t x : ℝ) := t * kernel d r t (t*x)
private def moment (d s t r x : ℝ) :=
  Real.exp (-r*x) * (4 * Real.sin (s*x) * Real.sin (t*x)) / x^(1+d)

variable {d r t u s a b : ℝ}

private theorem base_nn {x : ℝ} (hx : 0 < x) : 0 ≤ base d x :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity)

private theorem base_int (h : 1 < d) (k : d < 2) :
    IntegrableOn (base d) (Ioi 0) := by
  have hm : Measurable (base d) := by unfold base; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine IntegrableOn.union ?_ ?_
  · have hh : IntegrableOn (fun x : ℝ => x^(1-d)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith only [k]))
    refine Integrable.mono' hh hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc ?_)
    intro x hx
    rw [Real.norm_of_nonneg (base_nn hx.1),base]
    calc
      _ ≤ x^2 / x^(1+d) := div_le_div_of_nonneg_right
        (by linarith only [Real.one_sub_sq_div_two_le_cos (x:=x),sq_nonneg x])
        (Real.rpow_nonneg hx.1.le _)
      _ = x^(1-d) := by
        rw [show 1-d = (↑(2:ℕ):ℝ) - (1+d) by push_cast; ring,
          Real.rpow_sub hx.1,Real.rpow_natCast]
  · have hh := integrableOn_Ioi_rpow_of_lt
      (show -(1+d) < -1 by linarith only [h]) zero_lt_one
    refine Integrable.mono' (hh.const_mul 2) hm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
    intro x hx
    have p : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (base_nn p),base,Real.rpow_neg p.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith only [Real.neg_one_le_cos x])
      (by positivity)

private theorem kernel_int (hi : IntegrableOn (base d) (Ioi 0)) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    IntegrableOn (kernel d r t) (Ioi 0) := by
  have hm : Measurable (kernel d r t) := by unfold kernel base; fun_prop
  refine Integrable.mono' (hi.const_mul (t^d)) hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi ?_)
  intro y hy
  have hp := base_nn (d:=d) hy
  have he : Real.exp (-r*y/t) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr)
      (le_of_lt hy)) ht)
  unfold kernel
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) he) hp

private theorem raw_int (hi : IntegrableOn (base d) (Ioi 0)) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    IntegrableOn (raw d r t) (Ioi 0) := by
  rcases ht.eq_or_lt with e|ht
  · subst t
    rw [show raw d r 0 = fun _ => 0 by funext x; simp [raw]]
    exact integrableOn_zero
  have h := (integrableOn_Ioi_comp_mul_left_iff (kernel d r t) 0 ht).mpr
    (by rw [mul_zero]; exact kernel_int hi hr ht.le)
  exact h.const_mul t

private theorem scale (hd : 0 < d) (r : ℝ) (ht : 0 ≤ t) :
    (∫ x in Ioi 0, raw d r t x) = ∫ y in Ioi 0, kernel d r t y := by
  rcases ht.eq_or_lt with e|ht
  · subst t
    simp [raw,kernel,Real.zero_rpow hd.ne']
  unfold raw
  rw [integral_const_mul,← smul_eq_mul,integral_comp_mul_left_Ioi' _ _ ht,mul_zero]

private theorem raw_eq (d r : ℝ) (ht : 0 ≤ t) {x : ℝ} (hx : 0 < x) :
    raw d r t x = Real.exp (-r*x) * (1-Real.cos (t*x)) / x^(1+d) := by
  rcases ht.eq_or_lt with e|ht
  · subst t
    simp [raw]
  unfold raw kernel base
  rw [show -r*(t*x)/t = -r*x by field_simp,Real.mul_rpow ht.le hx.le,
    Real.rpow_add ht,Real.rpow_one]
  have p : 0 < t^d := by positivity
  field_simp

private theorem moment_eq (d r : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) {x : ℝ} (hx : 0 < x) :
    moment d s t r x = 2 * (raw d r (s+t) x - raw d r |s-t| x) := by
  have h : |s-t| * x = |(s-t)*x| := by rw [abs_mul,abs_of_pos hx]
  rw [moment,raw_eq d r (add_nonneg hs ht) hx,raw_eq d r (abs_nonneg _) hx,h,
    Real.cos_abs,sub_mul,add_mul,Real.cos_sub,Real.cos_add]
  ring

private theorem convert_int (hi : IntegrableOn (base d) (Ioi 0)) (hd : 0 < d)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    IntegrableOn (moment d s t r) (Ioi 0) ∧
    (∫ x in Ioi 0, moment d s t r x) =
      2 * ((∫ y in Ioi 0, kernel d r (s+t) y) - ∫ y in Ioi 0, kernel d r |s-t| y) := by
  have h₁ := raw_int hi hr (add_nonneg hs ht)
  have h₂ := raw_int hi hr (abs_nonneg (s-t))
  have eq : EqOn (moment d s t r)
      (fun x => 2 * (raw d r (s+t) x - raw d r |s-t| x)) (Ioi 0) :=
    fun _ h => moment_eq d r hs ht h
  constructor
  · exact IntegrableOn.congr_fun ((h₁.sub h₂).const_mul 2) eq.symm measurableSet_Ioi
  rw [setIntegral_congr_fun measurableSet_Ioi eq,integral_const_mul,integral_sub h₁ h₂,
    scale hd _ (add_nonneg hs ht),scale hd _ (abs_nonneg _)]

private theorem kernel_inc (hd : 0 < d) (hr : 0 ≤ r) (ht : 0 ≤ t) (hu : t ≤ u)
    {y : ℝ} (hy : 0 < y) : kernel d r t y ≤ kernel d r u y := by
  have pu := ht.trans hu
  apply mul_le_mul_of_nonneg_right _ (base_nn hy)
  rcases ht.eq_or_lt with e|ht
  · subst t
    rw [Real.zero_rpow hd.ne',zero_mul]
    positivity
  have h : -r*y/t ≤ -r*y/u := (div_le_div_iff₀ ht (ht.trans_le hu)).mpr
    (mul_le_mul_of_nonpos_left hu (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hy.le))
  exact mul_le_mul (Real.rpow_le_rpow ht.le hu hd.le) (Real.exp_le_exp.mpr h)
    (Real.exp_pos _).le (by positivity)

private theorem kernel_drop (hd : 0 < d)
    (mono : ∀ (a b y t u : ℝ), 0 ≤ a → a ≤ b → 0 < y → 0 < t → t ≤ u →
      t^d*(Real.exp (-a*y/t)-Real.exp (-b*y/t)) ≤
      u^d*(Real.exp (-a*y/u)-Real.exp (-b*y/u)))
    (ha : 0 ≤ a) (hb : a ≤ b) (ht : 0 ≤ t) (hu : t ≤ u)
    {y : ℝ} (hy : 0 < y) :
    kernel d a t y - kernel d b t y ≤ kernel d a u y - kernel d b u y := by
  unfold kernel
  rw [← sub_mul,← sub_mul,← mul_sub,← mul_sub]
  apply mul_le_mul_of_nonneg_right _ (base_nn hy)
  rcases ht.eq_or_lt with e|ht
  · subst t
    rw [Real.zero_rpow hd.ne',zero_mul]
    apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg hb) hy.le) hu))
  exact mono a b y t u ha hb hy ht hu

theorem solution (d : ℝ) (h : 1 < d) (k : d < 2)
    (mono : ∀ (a b y t u : ℝ), 0 ≤ a → a ≤ b → 0 < y → 0 < t → t ≤ u →
      t^d*(Real.exp (-a*y/t)-Real.exp (-b*y/t)) ≤
      u^d*(Real.exp (-a*y/u)-Real.exp (-b*y/u))) :
    let D := Set.Ioi (0 : ℝ)
    let f := fun x : ℝ => (1 - Real.cos x) / x^(1 + d)
    let C := ∫ x in D, f x
    MeasureTheory.IntegrableOn f D ∧
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    let g := fun r x : ℝ =>
      Real.exp (-r*x) * (4 * Real.sin (s*x) * Real.sin (t*x)) / x^(1+d)
    let J := fun r : ℝ => ∫ x in D, g r x
    (∀ r : ℝ, 0 ≤ r → MeasureTheory.IntegrableOn (g r) D) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 ≤ J b ∧ J b ≤ J a ∧ J a ≤ J 0) ∧
    J 0 = 2 * C * ((s+t)^d - |s-t|^d) := by
  have hi := base_int h k
  have hd := zero_lt_one.trans h
  refine ⟨hi,?_⟩
  intro s t hs ht
  have ht₁ := abs_nonneg (s-t)
  have ht₂ := add_nonneg hs ht
  have hu : |s-t| ≤ s+t := abs_le.mpr ⟨by linarith only [hs],by linarith only [ht]⟩
  let H := fun z r : ℝ => ∫ y in Ioi 0, kernel d r z y
  let J := fun r : ℝ => ∫ x in Ioi 0, moment d s t r x
  have eq (r : ℝ) (hr : 0 ≤ r) : J r = 2 * (H (s+t) r - H |s-t| r) :=
    (convert_int hi hd hs ht hr).2
  have anti (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) : J b ≤ J a := by
    have bn := ha.trans hb
    have v : H |s-t| a - H |s-t| b ≤ H (s+t) a - H (s+t) b := by
      unfold H
      have la := kernel_int hi ha ht₁
      have lb := kernel_int hi bn ht₁
      have ua := kernel_int hi ha ht₂
      have ub := kernel_int hi bn ht₂
      rw [← integral_sub la lb,← integral_sub ua ub]
      exact setIntegral_mono_on (la.sub lb) (ua.sub ub) measurableSet_Ioi
        (fun _ hy => kernel_drop hd mono ha hb ht₁ hu hy)
    rw [eq b bn,eq a ha]
    linarith only [v]
  refine ⟨fun _ hr => (convert_int hi hd hs ht hr).1,?_,?_⟩
  · intro a b ha hb
    refine ⟨?_,anti a b ha hb,anti 0 a le_rfl ha⟩
    change 0 ≤ J b
    have bn := ha.trans hb
    rw [eq b bn]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (setIntegral_mono_on (kernel_int hi bn ht₁) (kernel_int hi bn ht₂) measurableSet_Ioi
        (fun _ hy => kernel_inc hd bn ht₁ hu hy)))
  · change J 0 = 2 * (∫ x in Ioi 0, base d x) * ((s+t)^d - |s-t|^d)
    have z (u : ℝ) : H u 0 = u^d * ∫ x in Ioi 0, base d x := by
      simp only [H,kernel,neg_zero,zero_mul,zero_div,Real.exp_zero,mul_one,integral_const_mul]
    rw [eq 0 le_rfl,z,z]
    ring

end FracMoment
end

theorem Conjectures.Goldbach.RoughDampingOrderForFractionalSineMoments : (by
  classical
  exact
    ∀ d : ℝ, 1 < d → d < 2 →
    let D := Set.Ioi (0 : ℝ)
    let f := fun x : ℝ => (1 - Real.cos x) / x^(1 + d)
    let C := ∫ x in D, f x
    MeasureTheory.IntegrableOn f D ∧
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    let g := fun r x : ℝ =>
      Real.exp (-r*x) * (4 * Real.sin (s*x) * Real.sin (t*x)) / x^(1+d)
    let J := fun r : ℝ => ∫ x in D, g r x
    (∀ r : ℝ, 0 ≤ r → MeasureTheory.IntegrableOn (g r) D) ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → 0 ≤ J b ∧ J b ≤ J a ∧ J a ≤ J 0) ∧
    J 0 = 2 * C * ((s+t)^d - |s-t|^d)) := by
  intro d h k
  exact FracMoment.solution d h k (DampMono.mono d h)
