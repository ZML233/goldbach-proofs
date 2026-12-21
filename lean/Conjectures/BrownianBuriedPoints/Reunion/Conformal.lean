import Mathlib
import Conjectures.BrownianBuriedPoints.OrderedVisits.KoebeCore

section

/-
SPDX-License-Identifier: Apache-2.0

Conformal maps of the upper half plane with a vertical slit, and the
related maps that omit thin half ellipses. All formulae use the branch
with positive imaginary part on the open upper half plane.
-/

open Set Filter Metric Complex
open scoped Topology
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def upper : Set ℂ := {z | 0 < z.im}
lemma upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
lemma I_upper : I ∈ upper := by simp [upper]

lemma sqrt_sq (w : ℂ) : w.sqrt^2 = w := by
  rw [Complex.sqrt,← Complex.cpow_ofNat_mul, mul_inv_cancel₀ (by norm_num),Complex.cpow_one]

lemma sqrt_re (w : ℂ) (hw : w ∈ slitPlane) : 0 < w.sqrt.re := by
  have hp : 0 < ‖w‖ + w.re := by
    rcases mem_slitPlane_iff.mp hw with h|h
    · positivity
    · have hh := Complex.sq_norm w
      rw [Complex.normSq_apply] at hh
      nlinarith [sq_pos_of_ne_zero h,norm_nonneg w]
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp <;> positivity

lemma sq_real (w : ℂ) : (w^2).re = w.re^2 - w.im^2 := by
  rw [sq,Complex.mul_re]; ring
lemma sq_imag (w : ℂ) : (w^2).im = 2*w.re*w.im := by
  rw [sq,Complex.mul_im]; ring

lemma unique_upper {z w : ℂ} (hz : z ∈ upper) (hw : w ∈ upper) (he : z^2 = w^2) :
    z = w := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact h
  · subst z
    simp only [upper,mem_ofPred_eq,Complex.neg_im] at hz hw
    linarith

def cutRoot (w : ℂ) := Complex.I * Complex.sqrt (-w)

lemma cut_sq (w : ℂ) : cutRoot w ^ 2 = w := by
  unfold cutRoot
  rw [mul_pow,Complex.I_sq,sqrt_sq]
  ring

lemma cut_pos {w : ℂ} (hw : -w ∈ slitPlane) : cutRoot w ∈ upper := by
  simpa [cutRoot,upper] using sqrt_re _ hw

lemma cut_diff {w : ℂ} (hw : -w ∈ slitPlane) : DifferentiableAt ℂ cutRoot w :=
  ((Complex.differentiableAt_sqrt hw).comp w differentiableAt_id.neg).const_mul _

def off (h : ℝ) := {z : ℂ | z ∈ upper ∧ (z.re ≠ 0 ∨ h < z.im)}
def tip (h : ℝ) (z : ℂ) := cutRoot (z^2-(h:ℂ)^2)
def unzip (h : ℝ) (z : ℂ) := cutRoot (z^2+(h:ℂ)^2)

lemma tip_slit {z : ℂ} (hz : z ∈ upper) (h : ℝ) : -(z^2-(h:ℂ)^2) ∈ slitPlane := by
  rw [mem_slitPlane_iff,Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,
    sq_real,sq_imag,sq_real,sq_imag,Complex.ofReal_re,Complex.ofReal_im]
  change 0 < z.im at hz
  by_cases hr : z.re = 0
  · left; rw [hr]; nlinarith [sq_nonneg h]
  · right; simpa only [mul_zero,sub_zero,neg_ne_zero] using
      mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hr) hz.ne'

lemma unzip_slit {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ off h) :
    -(z^2+(h:ℂ)^2) ∈ slitPlane := by
  rw [mem_slitPlane_iff,Complex.neg_re,Complex.neg_im,Complex.add_re,Complex.add_im,
    sq_real,sq_imag,sq_real,sq_imag,Complex.ofReal_re,Complex.ofReal_im]
  obtain ⟨hz0,hz1⟩ := hz
  change 0 < z.im at hz0
  by_cases hr : z.re = 0
  · left
    rw [hr]
    have := hz1.resolve_left (not_not.mpr hr)
    nlinarith
  · right
    simpa only [mul_zero,add_zero,neg_ne_zero] using
      mul_ne_zero (mul_ne_zero (two_ne_zero' ℝ) hr) hz0.ne'

lemma tip_upper {z : ℂ} (hz : z ∈ upper) (h : ℝ) : tip h z ∈ upper :=
  cut_pos (tip_slit hz h)

lemma tip_sq (z : ℂ) (h : ℝ) : tip h z ^ 2 = z^2 - (h:ℂ)^2 := cut_sq _
lemma unzip_sq (z : ℂ) (h : ℝ) : unzip h z ^ 2 = z^2 + (h:ℂ)^2 := cut_sq _

lemma tip_parts {z : ℂ} (h : ℝ) :
    (tip h z).re * (tip h z).im = z.re*z.im ∧
      (tip h z).im^2 = (tip h z).re^2 + z.im^2 + h^2 - z.re^2 := by
  have hr := congrArg Complex.re (tip_sq z h)
  have hi := congrArg Complex.im (tip_sq z h)
  rw [Complex.sub_re,sq_real,sq_real,sq_real,Complex.ofReal_re,Complex.ofReal_im] at hr
  rw [Complex.sub_im,sq_imag,sq_imag,sq_imag,Complex.ofReal_re,Complex.ofReal_im] at hi
  constructor <;> linarith

lemma tip_off {z : ℂ} (hz : z ∈ upper) (h : ℝ) : tip h z ∈ off h := by
  have hi := tip_upper hz h
  refine ⟨hi,or_iff_not_imp_left.mpr ?_⟩
  intro he
  have hr := not_not.mp he
  obtain ⟨ha,hb⟩ := tip_parts (z := z) h
  change 0 < z.im at hz
  change 0 < (tip h z).im at hi
  have hr' : z.re = 0 := (mul_eq_zero.mp (ha.symm.trans (by rw [hr,zero_mul]))).resolve_right hz.ne'
  rw [hr, hr'] at hb
  nlinarith

lemma tip_diff {z : ℂ} (hz : z ∈ upper) (h : ℝ) : DifferentiableAt ℂ (tip h) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => w^2-(h:ℂ)^2) z :=
    ((hasDerivAt_id' z).differentiableAt.pow 2).sub_const _
  exact DifferentiableAt.comp z (f := fun w : ℂ => w^2-(h:ℂ)^2) (g := cutRoot)
    (cut_diff (tip_slit hz h)) hd

lemma unzip_diff {z : ℂ} {h : ℝ} (hh : 0 ≤ h) (hz : z ∈ off h) :
    DifferentiableAt ℂ (unzip h) z := by
  have hd : DifferentiableAt ℂ (fun w : ℂ => w^2+(h:ℂ)^2) z :=
    ((hasDerivAt_id' z).differentiableAt.pow 2).add_const _
  exact DifferentiableAt.comp z (f := fun w : ℂ => w^2+(h:ℂ)^2) (g := cutRoot)
    (cut_diff (unzip_slit hh hz)) hd

lemma unzip_pos {z : ℂ} {h : ℝ} (hh : 0 ≤ h) (hz : z ∈ off h) : unzip h z ∈ upper :=
  cut_pos (unzip_slit hh hz)

lemma tip_unzip {z : ℂ} {h : ℝ} (hh : 0 ≤ h) (hz : z ∈ off h) :
    tip h (unzip h z) = z :=
  unique_upper (tip_upper (unzip_pos hh hz) _) hz.1 (by rw [tip_sq,unzip_sq,add_sub_cancel_right])

lemma unzip_tip {z : ℂ} {h : ℝ} (hh : 0 ≤ h) (hz : z ∈ upper) :
    unzip h (tip h z) = z :=
  unique_upper (unzip_pos hh (tip_off hz _)) hz (by rw [unzip_sq,tip_sq,sub_add_cancel])

lemma tip_deriv {z : ℂ} (hz : z ∈ upper) (h : ℝ) :
    HasDerivAt (tip h) (z / tip h z) z := by
  have hne : tip h z ≠ 0 := by
    have hh : 0 < (tip h z).im := tip_upper hz _
    intro he
    simp [he] at hh
  have he : (fun w : ℂ => tip h w ^ 2) = (fun w : ℂ => w ^ 2 - (h:ℂ)^2) :=
    funext fun w => tip_sq w h
  have hd := (tip_diff hz h).hasDerivAt
  have hs : HasDerivAt (fun w : ℂ => tip h w ^ 2) _ z := hd.pow 2
  rw [he] at hs
  have h1 := hs.unique (((hasDerivAt_id' z).pow 2).sub_const ((h:ℂ)^2))
  norm_num at h1
  have h2 : deriv (tip h) z = z / tip h z := by
    rw [eq_div_iff hne]
    linear_combination h1 / 2
  rw [← h2]
  exact hd

def oval (a h : ℝ) (z : ℂ) := (a:ℂ)*z + (1-(a:ℂ))*tip h z

lemma oval_upper {z : ℂ} (hz : z ∈ upper) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (h : ℝ) : oval a h z ∈ upper := by
  have ht : 0 < (tip h z).im := tip_upper hz h
  change 0 < z.im at hz
  simp [upper,oval]
  nlinarith [mul_nonneg ha hz.le,mul_pos (sub_pos.mpr ha') ht]

lemma oval_deriv {z : ℂ} (hz : z ∈ upper) (a h : ℝ) :
    HasDerivAt (oval a h) ((a:ℂ)+(1-a)*(z/tip h z)) z := by
  have hd := ((hasDerivAt_id' z).const_mul (a:ℂ)).add ((tip_deriv hz h).const_mul (1-a : ℂ))
  rw [mul_one] at hd
  exact hd

lemma oval_inj {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (h : ℝ) :
    InjOn (oval a h) upper := by
  intro z hz w hw he
  have ht : 0 < (tip h z).im := tip_upper hz h
  have ht' : 0 < (tip h w).im := tip_upper hw h
  change 0 < z.im at hz
  change 0 < w.im at hw
  have hne : (a:ℂ)*(tip h z+tip h w) + (1-a)*(z+w) ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im hh
    simp only [Complex.add_im,Complex.mul_im,Complex.sub_im,Complex.one_re,Complex.one_im,
      Complex.sub_re, Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      sub_zero,Complex.zero_im] at hi
    nlinarith [mul_nonneg ha ht.le,mul_nonneg ha ht'.le,
      mul_pos (sub_pos.mpr ha') (add_pos hz hw)]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-w)*((a:ℂ)*(tip h z+tip h w) + (1-a)*(z+w)) = 0 from ?_)).resolve_right hne
  unfold oval at he
  linear_combination (tip h z+tip h w)*he - (1-a:ℂ)*tip_sq z h + (1-a:ℂ)*tip_sq w h


lemma oval_avoid {z : ℂ} (hz : z ∈ upper) {a h L m : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hm : 0 ≤ m) (hedge : L^2 + m^2 ≤ h^2)
    (hx : |(oval a h z).re| ≤ a*L) : (1-a)*m ≤ (oval a h z).im := by
  have hi : 0 < z.im := hz
  have ht : 0 < (tip h z).im := tip_upper hz h
  obtain ⟨he,he'⟩ := tip_parts (z := z) h
  have hr : |z.re| ≤ L := by
    simp only [oval,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,zero_mul] at hx
    rcases le_total 0 z.re with hw|hw
    · have hn : 0 ≤ (tip h z).re := nonneg_of_mul_nonneg_left
        (he.symm ▸ mul_nonneg hw hi.le) ht
      rw [abs_of_nonneg hw]
      apply (mul_le_mul_iff_right₀ ha).mp
      linarith [(abs_le.mp hx).2,mul_nonneg (sub_nonneg.mpr ha'.le) hn]
    · have hn : (tip h z).re ≤ 0 := nonpos_of_mul_nonpos_left
        (he.symm ▸ mul_nonpos_of_nonpos_of_nonneg hw hi.le) ht
      rw [abs_of_nonpos hw]
      apply (mul_le_mul_iff_right₀ ha).mp
      linarith [(abs_le.mp hx).1,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha'.le) hn]
  have hr' : z.re^2 ≤ L^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hr _
  have ht' : m ≤ (tip h z).im := by
    nlinarith [sq_nonneg (tip h z).re, sq_nonneg z.im]
  simp [oval]
  nlinarith [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr ha'.le)]

def rise (a h : ℝ) := 1 - (1-a)*h^2 / (1+Real.sqrt (1-(1-2*a)*h^2))

lemma rise_bounds {a h : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hh : h^2 < 1) :
    0 < rise a h ∧ rise a h ≤ 1 := by
  have h1 : 0 < 1-a := by linarith
  have hx : 0 ≤ (1-a)*h^2 := by positivity
  have hy := Real.sqrt_nonneg (1-(1-2*a)*h^2)
  unfold rise
  refine ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr ?_), sub_le_self _ (by positivity)⟩
  nlinarith [mul_nonneg ha (sq_nonneg h)]

def high (a h : ℝ) := Real.sqrt ((rise a h)^2 + h^2)

lemma rise_eq {a h : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hh : h^2 < 1) :
    a*rise a h + (1-a)*high a h = 1 := by
  have hr := rise_bounds ha ha' hh
  have hn := Real.sqrt_nonneg (1-(1-2*a)*h^2)
  have hsq := Real.sq_sqrt (show 0 ≤ 1-(1-2*a)*h^2 by nlinarith [mul_nonneg ha (sq_nonneg h)])
  have hs : (1-2*a)*rise a h = (1-a)*Real.sqrt (1-(1-2*a)*h^2)-a := by
    unfold rise
    field_simp
    linear_combination (a-1)*hsq
  have hz : (1-2*a)*(rise a h)^2 + 2*a*rise a h + (1-a)^2*h^2 = 1 := by
    apply mul_left_cancel₀ (show 1-2*a ≠ 0 by linarith)
    have he := congrArg (fun x : ℝ => x^2) (show (1-2*a)*rise a h+a =
      (1-a)*Real.sqrt (1-(1-2*a)*h^2) by linarith)
    linear_combination he + (1-a)^2*hsq
  have hhi : 0 ≤ high a h := Real.sqrt_nonneg _
  have hhi' : high a h ^ 2 = (rise a h)^2 + h^2 := Real.sq_sqrt (by positivity)
  have he : ((1-a)*high a h)^2 = (1-a*rise a h)^2 := by
    rw [mul_pow,hhi']
    linarith only [hz]
  have hp : 0 ≤ 1-a*rise a h := by nlinarith [hr.2]
  have hq := (sq_eq_sq₀ (mul_nonneg (by linarith : 0 ≤ 1-a) hhi) hp).mp he
  linarith

lemma tip_pole {a h : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hh : h^2 < 1) :
    tip h ((rise a h:ℂ)*I) = (high a h:ℂ)*I := by
  have hr := (rise_bounds ha ha' hh).1
  have ht : 0 < high a h := Real.sqrt_pos.mpr (by positivity)
  apply unique_upper (tip_upper (by simpa [upper] using hr) h) (by simpa [upper] using ht)
  have hs : high a h ^ 2 = (rise a h)^2+h^2 := Real.sq_sqrt (by positivity)
  rw [tip_sq,mul_pow,mul_pow,Complex.I_sq,← Complex.ofReal_pow (high a h),hs]
  push_cast
  ring

def normalized (a h : ℝ) (z : ℂ) := oval a h (rise a h*z)
def radial (a h : ℝ) := 1-(1-a)*h^2/high a h

lemma norm_pole {a h : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hh : h^2 < 1) :
    normalized a h I = I := by
  unfold normalized oval
  rw [tip_pole ha ha' hh]
  have he := congrArg (fun x : ℝ => (x:ℂ)*I) (rise_eq ha ha' hh)
  push_cast at he
  linear_combination he

lemma norm_deriv {a h : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2) (hh : h^2 < 1) :
    HasDerivAt (normalized a h) (radial a h:ℂ) I := by
  have hr := (rise_bounds ha ha' hh).1
  have ht : 0 < high a h := Real.sqrt_pos.mpr (by positivity)
  have hm : (rise a h:ℂ)*I ∈ upper := by simpa [upper] using hr
  have hd := (oval_deriv hm a h).comp I ((hasDerivAt_id' I).const_mul (rise a h:ℂ))
  rw [tip_pole ha ha' hh,mul_one,mul_div_mul_right _ _ Complex.I_ne_zero] at hd
  have he : (a+(1-(a:ℂ))*((rise a h:ℂ)/(high a h:ℂ)))*(rise a h:ℂ) = (radial a h:ℂ) := by
    norm_cast
    unfold radial
    have hs : high a h ^ 2 = (rise a h)^2+h^2 := Real.sq_sqrt (by positivity)
    field_simp
    linear_combination high a h * rise_eq ha ha' hh - (1-a) * hs
  rw [he] at hd
  exact hd

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Gluing across a straight boundary using the rectangle form of Morera's
theorem. We only require continuity on the common boundary.
-/
open Set Filter Metric Complex MeasureTheory
open scoped Topology Interval ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

lemma rectangle_side {S : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f S)
    (hd : ∀ z ∈ S, z.im ≠ 0 → DifferentiableAt ℂ f z)
    (v w : ℂ) (hs : Rectangle v w ⊆ S)
    (h0 : 0 ∉ Ioo (min v.im w.im) (max v.im w.im)) :
    wedgeIntegral v w f + wedgeIntegral w v f = 0 := by
  rw [wedgeIntegral_add_wedgeIntegral_eq]
  refine integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    f v w (hc.mono hs) ?_
  intro z hz
  have hx := mem_reProdIm.mp hz
  have hne : z.im ≠ 0 := fun e => h0 (e ▸ hx.2)
  have hm : z ∈ Rectangle v w := by
    exact mem_reProdIm.mpr ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.le,hx.2.2.le⟩⟩
  exact (hd z (hs hm) hne).differentiableWithinAt

lemma across_axis {S : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f S)
    (hd : ∀ z ∈ S, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    IsConservativeOn f S := by
  intro z w hs
  rw [← add_eq_zero_iff_eq_neg]
  by_cases h0 : 0 ∈ Ioo (min z.im w.im) (max z.im w.im)
  · have hv : (0:ℝ) ∈ [[z.im,w.im]] := ⟨h0.1.le,h0.2.le⟩
    have h1 : Rectangle z (w.re:ℂ) ⊆ S := by
      intro u hu
      simp only [Rectangle,mem_reProdIm,Complex.ofReal_re,Complex.ofReal_im] at hu
      exact hs (mem_reProdIm.mpr ⟨hu.1,uIcc_subset_uIcc left_mem_uIcc hv hu.2⟩)
    have h2 : Rectangle (z.re:ℂ) w ⊆ S := by
      intro u hu
      simp only [Rectangle,mem_reProdIm,Complex.ofReal_re,Complex.ofReal_im] at hu
      exact hs (mem_reProdIm.mpr ⟨hu.1,uIcc_subset_uIcc hv right_mem_uIcc hu.2⟩)
    have hA := rectangle_side hc hd _ _ h1 (by simp [mem_Ioo]; grind)
    have hB := rectangle_side hc hd _ _ h2 (by simp [mem_Ioo]; grind)
    have hi (x : ℝ) (hx : x ∈ [[z.re,w.re]]) (a b : ℝ)
        (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]]) :
        IntervalIntegrable (fun t : ℝ => f (x+t*I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine hc.comp (f := fun t : ℝ => (x:ℂ)+t*I) (by fun_prop) ?_
      intro y hy
      apply hs
      simpa [Rectangle,mem_reProdIm] using And.intro hx (uIcc_subset_uIcc ha hb hy)
    have hh (x : ℝ) (hx : x ∈ [[z.re,w.re]]) :=
      intervalIntegral.integral_add_adjacent_intervals (hi x hx _ _ left_mem_uIcc hv)
        (hi x hx _ _ hv right_mem_uIcc)
    rw [wedgeIntegral_add_wedgeIntegral_eq] at hA hB ⊢
    simp only [Complex.ofReal_re,Complex.ofReal_im] at hA hB
    rw [← hh _ right_mem_uIcc,← hh _ left_mem_uIcc,smul_add,smul_add]
    have hsum := congrArg₂ (fun x y : ℂ => x+y) hA hB
    rw [add_zero] at hsum
    rw [← hsum]
    abel
  exact rectangle_side hc hd z w hs h0

lemma removable_axis {S : Set ℂ} (hs : IsOpen S) {f : ℂ → ℂ} (hc : ContinuousOn f S)
    (hd : ∀ z ∈ S, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    DifferentiableOn ℂ f S := by
  intro z hz
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp hs z hz
  exact ((IsExactOn.differentiableOn isOpen_ball
    (((across_axis hc hd).mono he).isExactOn_ball (hc.mono he))).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableWithinAt

def mirror (f : ℂ → ℂ) (z : ℂ) := if 0 ≤ z.im then f z else (conj (f (conj z)))⁻¹

lemma mirror_diff {S : Set ℂ} (hs : IsOpen S) (he : ∀ z ∈ S, conj z ∈ S)
    {f : ℂ → ℂ} (hc : ContinuousOn f (S ∩ {z | 0 ≤ z.im}))
    (hd : ∀ z ∈ S, 0 < z.im → DifferentiableAt ℂ f z)
    (hn : ∀ z ∈ S, 0 < z.im → f z ≠ 0)
    (hr : ∀ z ∈ S, z.im = 0 → ‖f z‖ = 1) :
    DifferentiableOn ℂ (mirror f) S := by
  have hall (z : ℂ) (hz : z ∈ S) (hi : 0 ≤ z.im) : f z ≠ 0 := by
    rcases hi.eq_or_lt with h|h
    · exact norm_ne_zero_iff.mp ((hr z hz h.symm).trans_ne one_ne_zero)
    exact hn z hz h
  have hp : ContinuousOn (mirror f) (S ∩ {z | 0 ≤ z.im}) :=
    hc.congr (fun z h => ite_eq_left h.2)
  have hm : ContinuousOn (mirror f) (S ∩ {z | z.im ≤ 0}) := by
    have hm' : MapsTo (conj : ℂ → ℂ) (S ∩ {z | z.im ≤ 0}) (S ∩ {z | 0 ≤ z.im}) := by
      intro z hz
      exact ⟨he _ hz.1,by simpa using hz.2⟩
    have hh := (Complex.continuous_conj.comp_continuousOn
      (hc.comp Complex.continuous_conj.continuousOn hm')).inv₀
        (fun z hz => by
          have hx := hm' hz
          simpa using hall _ hx.1 hx.2)
    apply hh.congr
    intro z hz
    change mirror f z = (conj (f (conj z)))⁻¹
    unfold mirror
    split
    · rename_i h
      have hi := le_antisymm hz.2 h
      have hcz : conj z = z := by apply Complex.ext <;> simp [hi]
      rw [hcz]
      have hz' : f z ≠ 0 := hall z hz.1 h
      have hnc : conj (f z) ≠ 0 := by simpa using hz'
      rw [← one_div,eq_div_iff hnc,Complex.mul_conj,
        Complex.normSq_eq_norm_sq,hr z hz.1 hi]
      simp
    rfl
  have hm0 : ContinuousOn (mirror f) S := by
    have hun : S = (S ∩ {z | 0 ≤ z.im}) ∪ (S ∩ {z | z.im ≤ 0}) := by
      ext z
      simp only [mem_union,mem_inter_iff,mem_ofPred_eq]
      exact ⟨fun h => (le_total 0 z.im).imp (fun t => ⟨h,t⟩) (fun t => ⟨h,t⟩),
        fun h => h.elim And.left And.left⟩
    intro z hz
    rcases lt_trichotomy 0 z.im with h|h|h
    · exact (hp.continuousAt (inter_mem (hs.mem_nhds hz)
        (mem_of_superset (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h))
          (fun w hk => show (0:ℝ) ≤ w.im from le_of_lt (show 0 < w.im from hk))))).continuousWithinAt
    · have had := (hp z ⟨hz,h.le⟩).union (hm z ⟨hz,h.ge⟩)
      rw [← hun] at had
      exact had
    · exact (hm.continuousAt (inter_mem (hs.mem_nhds hz)
        (mem_of_superset (Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h))
          (fun w hk => show w.im ≤ (0:ℝ) from le_of_lt (show w.im < 0 from hk))))).continuousWithinAt
  apply removable_axis hs hm0
  intro z hz hne
  rcases lt_or_gt_of_ne hne with hi|hi
  · have hcj : 0 < (conj z).im := by simpa
    have hd' := (hd (conj z) (he z hz) hcj).conj_conj
    rw [starRingEnd_self_apply] at hd'
    have h1 := hd'.inv (by simpa using hn (conj z) (he z hz) hcj)
    apply h1.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (gt_mem_nhds hi)] with w hw
    exact ite_eq_right (not_le.mpr hw)
  · apply (hd z hz hi).congr_of_eventuallyEq
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hi)] with w hw
    exact ite_eq_left hw.le

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Disk and half plane coordinates. The centre is sent to i and the marked
boundary point to zero.
-/
open Set Filter Metric Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

def disk := ball (0:ℂ) 1
def circ := sphere (0:ℂ) 1
def cay (z : ℂ) := (I-z)/(I+z)
def port (z : ℂ) := I*((1-z)/(1+z))
def turn (e : ℝ) (z : ℂ) := (z+e)/(1-e*z)

lemma in_disk {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk]
lemma on_circ {z : ℂ} : z ∈ circ ↔ ‖z‖ = 1 := by simp [circ]
lemma open_disk : IsOpen disk := isOpen_ball
lemma zero_disk : (0:ℂ) ∈ disk := by simp [disk]
lemma cay_ne {z : ℂ} (hz : 0 ≤ z.im) : I+z ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp at hh
  linarith

lemma port_ne {z : ℂ} (hz : z ∈ disk) : 1+z ≠ 0 := by
  intro h
  have : z = -1 := by linear_combination h
  simp [this,disk] at hz

lemma cay_port {z : ℂ} (hz : 1+z ≠ 0) : cay (port z) = z := by
  have h : I+port z = 2*I/(1+z) := by unfold port; field_simp; ring
  unfold cay
  rw [h]
  unfold port
  field_simp
  ring

lemma port_cay {z : ℂ} (hz : I+z ≠ 0) : port (cay z) = z := by
  have h : 1+cay z = 2*I/(I+z) := by unfold cay; field_simp; ring
  unfold port
  rw [h]
  unfold cay
  field_simp
  ring

lemma cay_diff {z : ℂ} (hz : I+z ≠ 0) : DifferentiableAt ℂ cay z := by
  unfold cay; fun_prop (disch := exact hz)
lemma port_diff {z : ℂ} (hz : 1+z ≠ 0) : DifferentiableAt ℂ port z := by
  unfold port; fun_prop (disch := exact hz)

lemma cay_norm {z : ℂ} : ‖I+z‖^2 - ‖I-z‖^2 = 4*z.im := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
  ring

lemma cay_maps : MapsTo cay upper disk := by
  intro z hz
  change 0 < z.im at hz
  rw [in_disk,cay,norm_div,div_lt_one (norm_pos_iff.mpr (cay_ne hz.le))]
  nlinarith [cay_norm (z := z),norm_nonneg (I+z)]

lemma cay_real (t : ℝ) : cay t ∈ circ := by
  have h := cay_norm (z := (t:ℂ))
  rw [Complex.ofReal_im] at h
  have he := (sq_eq_sq₀ (norm_nonneg (I-(t:ℂ))) (norm_nonneg (I+(t:ℂ)))).mp
    (by linarith)
  rw [on_circ,cay,norm_div,he,div_self (norm_ne_zero_iff.mpr (cay_ne (by simp)))]

lemma port_im (z : ℂ) : (port z).im = (1-‖z‖^2)/‖1+z‖^2 := by
  simp only [port,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,zero_add,one_mul,
    Complex.div_re,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.sq_norm]
  rw [← add_div]
  congr 1
  rw [Complex.normSq_apply]
  ring

lemma port_maps : MapsTo port disk upper := by
  intro z hz
  have hn := norm_pos_iff.mpr (port_ne hz)
  change 0 < (port z).im
  rw [port_im]
  exact div_pos (by nlinarith [in_disk.mp hz,norm_nonneg z]) (by positivity)

lemma cay_bij : BijOn cay upper disk := by
  refine ⟨cay_maps,?_,?_⟩
  · exact (show LeftInvOn port cay upper from fun _ hz =>
      port_cay (cay_ne (le_of_lt hz))).injOn
  · exact fun z hz => ⟨port z,port_maps hz,cay_port (port_ne hz)⟩

lemma port_bij : BijOn port disk upper := by
  refine ⟨port_maps,?_,?_⟩
  · exact (show LeftInvOn cay port disk from fun _ hz => cay_port (port_ne hz)).injOn
  · exact fun z hz => ⟨cay z,cay_maps hz,port_cay (cay_ne (le_of_lt hz))⟩

lemma cay_I : cay I = 0 := by simp [cay]
lemma cay_zero : cay 0 = 1 := by simp [cay]
lemma port_zero : port 0 = I := by simp [port]
lemma port_one : port 1 = 0 := by simp [port]

lemma cay_conj {z : ℂ} (hn : I-z ≠ 0) : cay (conj z) = (conj (cay z))⁻¹ := by
  unfold cay
  rw [map_div₀,map_sub,map_add,Complex.conj_I,inv_div]
  have h : I+conj z ≠ 0 := by
    intro e
    apply hn
    have hh := congrArg (conj : ℂ → ℂ) e
    rw [map_add,Complex.conj_I,starRingEnd_self_apply,map_zero] at hh
    linear_combination -hh
  rw [show -I+conj z = -(I-conj z) by ring, show -I-conj z = -(I+conj z) by ring]
  rw [neg_div_neg_eq]

lemma turn_ne (e : ℝ) {z : ℂ} (hz : z ∈ upper) : 1-(e:ℂ)*z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi
  change 0 < z.im at hz
  rcases hi with h1|h2
  · simp [h1] at h
  exact hz.ne' h2

lemma turn_maps (e : ℝ) : MapsTo (turn e) upper upper := by
  intro z hz
  have hp := Complex.normSq_pos.mpr (turn_ne e hz)
  change 0 < z.im at hz
  change 0 < (turn e z).im
  rw [turn,Complex.div_im,←sub_div]
  refine div_pos ?_ hp
  simp only [Complex.add_im,Complex.ofReal_im,Complex.sub_re,Complex.one_re,
    Complex.mul_re,Complex.ofReal_re,zero_mul,Complex.add_re,Complex.sub_im,
    Complex.one_im,Complex.mul_im,sub_zero,add_zero]
  nlinarith [mul_nonneg (sq_nonneg e) hz.le]

lemma turn_neg (e : ℝ) {z : ℂ} (hz : z ∈ upper) : turn (-e) (turn e z) = z := by
  have h := turn_ne e hz
  have h' := turn_ne (-e) (turn_maps e hz)
  unfold turn
  rw [div_eq_iff (show 1-↑(-e)*((z+↑e)/(1-↑e*z)) ≠ (0:ℂ) from h')]
  push_cast
  linear_combination div_mul_cancel₀ (z+(e:ℂ)) h

lemma turn_I (e : ℝ) : turn e I = I := by
  rw [turn,div_eq_iff (turn_ne e I_upper)]
  linear_combination (e:ℂ)*Complex.I_sq

lemma turn_deriv (e : ℝ) {z : ℂ} (hz : z ∈ upper) :
    HasDerivAt (turn e) ((1+(e:ℂ)^2)/(1-e*z)^2) z := by
  have hd := ((hasDerivAt_id' z).add_const (e:ℂ)).div
    (((hasDerivAt_id' z).const_mul (e:ℂ)).const_sub 1) (turn_ne e hz)
  convert hd using 1
  · rfl
  ring

lemma turn_scale (e : ℝ) : ‖deriv (turn e) I‖ = 1 := by
  rw [(turn_deriv e I_upper).deriv, norm_div,norm_pow,Complex.sq_norm,Complex.normSq_apply]
  have he : 1+(e:ℂ)^2 = ((1+e^2:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_sub,mul_one,sub_zero,add_zero,
    Complex.one_im,Complex.mul_im,Complex.sub_im,neg_mul_neg]
  rw [←sq,div_self (by positivity)]

lemma turn_bij (e : ℝ) : BijOn (turn e) upper upper := by
  refine ⟨turn_maps e,(show LeftInvOn (turn (-e)) (turn e) upper from
    fun _ hz => turn_neg e hz).injOn,?_⟩
  intro z hz
  refine ⟨turn (-e) z,turn_maps (-e) hz,?_⟩
  simpa using turn_neg (-e) hz

end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Boundary continuation for a uniformizing coordinate in a subdomain of
the unit disk. A bound on the derivative follows by comparing two
applications of Schwarz's lemma.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

structure Atlas where
  U : Set ℂ
  out : ℂ → ℂ
  inn : ℂ → ℂ
  op : IsOpen U
  sub : U ⊆ disk
  dOut : DifferentiableOn ℂ out disk
  dIn : DifferentiableOn ℂ inn U
  outTo : MapsTo out disk U
  inTo : MapsTo inn U disk
  left : ∀ z ∈ disk, inn (out z) = z
  right : ∀ z ∈ U, out (inn z) = z

namespace Atlas
variable (A : Atlas)

lemma out_inj : InjOn A.out disk := fun x hx y hy h =>
  (A.left x hx).symm.trans ((congrArg A.inn h).trans (A.left y hy))

lemma in_inj : InjOn A.inn A.U := fun x hx y hy h =>
  (A.right x hx).symm.trans ((congrArg A.out h).trans (A.right y hy))

lemma image_disk : A.out '' disk = A.U :=
  Subset.antisymm A.outTo.image_subset (fun z hz => ⟨A.inn z,A.inTo hz,A.right z hz⟩)

lemma out_diff {z : ℂ} (hz : z ∈ disk) : DifferentiableAt ℂ A.out z :=
  A.dOut.differentiableAt (open_disk.mem_nhds hz)

lemma in_diff {z : ℂ} (hz : z ∈ A.U) : DifferentiableAt ℂ A.inn z :=
  A.dIn.differentiableAt (A.op.mem_nhds hz)

lemma deriv_inv {z : ℂ} (hz : z ∈ A.U) :
    ‖deriv A.out (A.inn z)‖ * ‖deriv A.inn z‖ = 1 := by
  have he : A.out ∘ A.inn =ᶠ[𝓝 z] id := by
    filter_upwards [A.op.mem_nhds hz] with w hw using A.right w hw
  rw [← norm_mul,← deriv_comp z (A.out_diff (A.inTo hz)) (A.in_diff hz),he.deriv_eq]
  simp

lemma schwarz {z : ℂ} (hz : z ∈ A.U) :
    ‖diskMobius (-A.out 0) z‖ ≤ ‖A.inn z‖ := by
  have hp : ‖-A.out 0‖ < 1 := by
    rw [norm_neg]; exact in_disk.mp (A.sub (A.outTo zero_disk))
  have hm : ∀ w ∈ disk, ‖A.out w‖ < 1 := fun _ h => in_disk.mp (A.sub (A.outTo h))
  have hd : DifferentiableOn ℂ (diskMobius (-A.out 0) ∘ A.out) disk := by
    intro w hw
    exact ((diskMobius_hasDerivAt hp (hm _ hw)).differentiableAt.comp w
      (A.out_diff hw)).differentiableWithinAt
  have hs := norm_le_norm_of_mapsTo_ball hd
    (fun w hw => ball_subset_closedBall (diskMobius_mem_ball hp (hm _ hw)))
    (by simp [diskMobius]) (in_disk.mp (A.inTo hz))
  simpa only [Function.comp_apply,A.right z hz] using hs

lemma schwarz_center {z : ℂ} (hp : A.out 0 = 0) (hz : z ∈ A.U) : ‖z‖ ≤ ‖A.inn z‖ := by
  simpa [hp,diskMobius] using A.schwarz hz

def K := 2 / (1-‖A.out 0‖)^2

lemma K_pos : 0 < A.K := by
  have h := sub_pos.mpr (in_disk.mp (A.sub (A.outTo zero_disk)))
  unfold K
  positivity

lemma distance_bound {z : ℂ} (hz : z ∈ A.U) : 1 - ‖A.inn z‖^2 ≤ A.K * (1-‖z‖) := by
  let p := -A.out 0
  have hp : ‖p‖ < 1 := by
    rw [show p = -A.out 0 from rfl,norm_neg]
    exact in_disk.mp (A.sub (A.outTo zero_disk))
  have hz' := in_disk.mp (A.sub hz)
  have h1 := A.schwarz hz
  have h2 : 1 - ‖A.inn z‖ ^ 2 ≤ 1 - ‖diskMobius p z‖ ^ 2 :=
    sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) _
  have hd : 1 - ‖p‖ ≤ ‖1 + conj p * z‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-(conj p*z))
    rw [norm_one,norm_neg,norm_mul,norm_conj,sub_neg_eq_add] at h
    exact le_trans (sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg p) hz'.le) _) h
  have hd' := lt_of_lt_of_le (sub_pos.mpr hp) hd
  have hid : ‖1 + conj p * z‖^2 - ‖z+p‖^2 = (1-‖p‖^2)*(1-‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  apply h2.trans
  have hK : A.K = 2 / (1-‖p‖)^2 := by simp [K,p]
  have hp0 := sub_pos.mpr hp
  have hz0 := sub_pos.mpr hz'
  rw [hK,diskMobius,norm_div,div_pow,
    show 1 - ‖z+p‖^2 / ‖1+conj p*z‖^2 =
      (‖1+conj p*z‖^2 - ‖z+p‖^2) / ‖1+conj p*z‖^2 by
        rw [sub_div,div_self (by positivity)],hid,div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (pow_le_pow_left₀ hp0.le hd 2)
  exact (mul_le_of_le_one_left (by nlinarith [norm_nonneg z] : 0 ≤ 1-‖z‖^2)
    (sub_le_self _ (sq_nonneg ‖p‖))).trans (by nlinarith [sq_nonneg (1-‖z‖)])

lemma in_bound {z : ℂ} (hz : z ∈ A.U) (hs : ball z (1-‖z‖) ⊆ A.U) :
    ‖deriv A.inn z‖ ≤ A.K := by
  have hp := sub_pos.mpr (in_disk.mp (A.sub hz))
  have hs' := hs
  rw [← A.image_disk] at hs'
  have h := (schwarz_ball_bounds A.dOut A.out_inj (A.inTo hz) hp
    (by rwa [A.right z hz])).1
  have ht := mul_le_mul_of_nonneg_right h (norm_nonneg (deriv A.inn z))
  rw [mul_assoc,A.deriv_inv hz,mul_one] at ht
  exact le_of_mul_le_mul_left (by rw [mul_comm _ A.K]; exact ht.trans (A.distance_bound hz)) hp

def ext := extendFrom A.U A.inn

lemma ext_in : EqOn A.ext A.inn A.U := extendFrom_extends A.dIn.continuousOn

lemma cap_extension {x : ℂ} {r : ℝ} (hx : x ∈ circ) (hr : 0 < r)
    (hs : ball x (2*r) ∩ disk ⊆ A.U) :
    ∃ g : ℂ → ℂ, Continuous g ∧ EqOn A.inn g (ball x r ∩ disk) ∧
      EqOn A.ext g (ball x r ∩ closure disk) ∧
      ∀ y ∈ ball x r ∩ circ, ‖g y‖ = 1 := by
  have small : ball x r ∩ disk ⊆ A.U :=
    (inter_subset_inter (ball_subset_ball (by linarith : r ≤ 2*r)) (Subset.refl disk)).trans hs
  have hsb (z : ℂ) (hz : z ∈ ball x r ∩ disk) : ball z (1-‖z‖) ⊆ A.U := by
    have ht := mem_ball.mp hz.1
    have he : 1 - ‖z‖ ≤ dist z x := by
      rw [dist_comm,dist_eq_norm_sub,← on_circ.mp hx]
      exact norm_sub_norm_le _ _
    intro w hw
    have hw' := mem_ball.mp hw
    apply hs
    constructor
    · exact mem_ball.mpr (by linarith [dist_triangle w z x])
    rw [disk,mem_ball]
    rw [← dist_zero_right z] at hw'
    linarith [dist_triangle w z 0]
  have hl : LipschitzOnWith ⟨A.K,A.K_pos.le⟩ A.inn (ball x r ∩ disk) := by
    exact Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ hz => A.in_diff (small hz))
      (fun z hz => A.in_bound (small hz) (hsb z hz))
        ((convex_ball x r).inter (convex_ball _ _))
  obtain ⟨g,hg,hfg⟩ := hl.extend_finite_dimension
  refine ⟨g,hg.continuous,hfg,?_,?_⟩
  · intro y hy
    have hu := isOpen_ball.inter_closure hy
    apply extendFrom_eq (closure_mono small hu)
    apply (hg.continuous.continuousAt.continuousWithinAt (s := A.U)).tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy.1),self_mem_nhdsWithin]
      with w hw hw' using (hfg ⟨hw,A.sub hw'⟩).symm
  · let C := {w : ℂ | ‖g w‖ ≤ 1 ∧ 1-‖g w‖^2 ≤ A.K*(1-‖w‖)}
    have hc : IsClosed C := (isClosed_le hg.continuous.norm continuous_const).inter
      (isClosed_le (continuous_const.sub (hg.continuous.norm.pow 2))
        (continuous_const.mul (continuous_const.sub continuous_norm)))
    have hb : ball x r ∩ disk ⊆ C := by
      intro w hw
      change ‖g w‖ ≤ 1 ∧ 1-‖g w‖^2 ≤ A.K*(1-‖w‖)
      rw [← hfg hw]
      exact ⟨(in_disk.mp (A.inTo (small hw))).le,A.distance_bound (small hw)⟩
    intro y hy
    have hyc : y ∈ closure disk := by
      rw [disk,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,on_circ.mp hy.2]
    obtain ⟨he,he'⟩ := closure_minimal hb hc (isOpen_ball.inter_closure ⟨hy.1,hyc⟩)
    rw [on_circ.mp hy.2,sub_self,mul_zero] at he'
    nlinarith [norm_nonneg (g y)]

end Atlas

def rev (z : ℂ) := (conj z)⁻¹

lemma rev_rev (z : ℂ) : rev (rev z) = z := by simp [rev]
lemma norm_rev (z : ℂ) : ‖rev z‖ = ‖z‖⁻¹ := by simp [rev]

lemma circle_mul {x : ℂ} (hx : x ∈ circ) : x * conj x = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,on_circ.mp hx]
  simp

lemma rot_cay {x v : ℂ} (hx : x ∈ circ) (hv : 1+conj x*v ≠ 0) :
    x*cay (port (conj x*v)) = v := by rw [cay_port hv,← mul_assoc,circle_mul hx,one_mul]

lemma rev_mul {x v : ℂ} (hx : x ∈ circ) : rev (x*v) = x*rev v := by
  have he : (conj x)⁻¹ = x := (eq_inv_of_mul_eq_one_left (circle_mul hx)).symm
  rw [rev,map_mul,mul_inv,he,rev]

lemma port_out {z : ℂ} (hn : 1+z ≠ 0) : 0 ≤ (port z).im ↔ ‖z‖ ≤ 1 := by
  rw [port_im,le_div_iff₀ (by positivity),zero_mul]
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

def doubled (G : ℂ → ℂ) (z : ℂ) := if ‖z‖ ≤ 1 then G z else rev (G (rev z))

lemma doubled_coord (G : ℂ → ℂ) {x v : ℂ} (hx : x ∈ circ) (hv : 1+conj x*v ≠ 0)
    (hv' : I - port (conj x * v) ≠ 0) :
    doubled G v = mirror (fun z => G (x*cay z)) (port (conj x*v)) := by
  have he : 0 ≤ (port (conj x * v)).im ↔ ‖v‖ ≤ 1 := by
    rw [port_out hv,norm_mul,norm_conj,on_circ.mp hx,one_mul]
  unfold doubled mirror
  simp only [he,rot_cay hx hv,cay_conj hv']
  have ht : x * (conj (cay (port (conj x * v))))⁻¹ = rev v := by
    rw [← show rev (x*cay (port (conj x*v))) = rev v from congrArg rev (rot_cay hx hv),
      rev_mul hx]
    rfl
  rw [ht]
  rfl

set_option maxHeartbeats 500000 in
lemma doubled_holo {G g : ℂ → ℂ} {x : ℂ} (hx : x ∈ circ) {r : ℝ} (hr : 0 < r)
    (hg : Continuous g) (he : EqOn G g (ball x r ∩ closure disk))
    (hm : ∀ y ∈ ball x r ∩ circ, ‖g y‖ = 1)
    (hd : ∀ y ∈ ball x r ∩ disk, DifferentiableAt ℂ G y)
    (hn : ∀ y ∈ ball x r ∩ disk, G y ≠ 0) :
    DifferentiableAt ℂ (doubled G) x := by
  let f : ℂ → ℂ := fun z => x*cay z
  have hf0 : f 0 = x := by simp [f,cay_zero]
  have hf : ∀ z : ℂ, 0 ≤ z.im → DifferentiableAt ℂ f z :=
    fun _ h => (cay_diff (cay_ne h)).const_mul x
  have hnb : ∀ᶠ z in 𝓝 (0:ℂ), f z ∈ ball x r :=
    (hf 0 (by simp)).continuousAt.eventually
      (isOpen_ball.mem_nhds (by rw [hf0]; exact mem_ball_self hr))
  obtain ⟨s,hs0,hs'⟩ := Metric.mem_nhds_iff.mp hnb
  have hh {z : ℂ} (hz : z ∈ ball 0 s) : f z ∈ ball x r := hs' hz
  have hreal {z : ℂ} (hz : z.im = 0) : f z ∈ circ := by
    have heq : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz]
    simp only [f,on_circ,norm_mul,on_circ.mp hx,one_mul]
    exact heq ▸ on_circ.mp (cay_real z.re)
  have hin {z : ℂ} (hz : 0 < z.im) : f z ∈ disk := by
    rw [in_disk,show f z = x*cay z from rfl,norm_mul,on_circ.mp hx,one_mul]
    exact in_disk.mp (cay_maps hz)
  have hdc : DifferentiableOn ℂ (mirror (fun z => G (f z))) (ball 0 s) := by
    apply mirror_diff isOpen_ball (fun z hz => by simpa using hz)
    · apply (hg.comp_continuousOn (f := f) (s := ball 0 s ∩ {z | 0 ≤ z.im})
        (fun z hz => (hf z hz.2).continuousAt.continuousWithinAt)).congr
      intro z hz
      apply he
      refine ⟨hh hz.1,?_⟩
      rcases (show 0 ≤ z.im from hz.2).eq_or_lt with h|h
      · rw [disk,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,
          on_circ.mp (hreal h.symm)]
      exact subset_closure (hin h)
    · intro z h hz
      exact (hd _ ⟨hh h,hin hz⟩).comp z (hf z hz.le)
    · intro z h hz
      exact hn _ ⟨hh h,hin hz⟩
    · intro z h hz
      have hc : f z ∈ closure disk := by
        rw [disk,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,on_circ.mp (hreal hz)]
      rw [he ⟨hh h,hc⟩]
      exact hm _ ⟨hh h,hreal hz⟩
  have he1 : conj x*x = 1 := (mul_comm _ _).trans (circle_mul hx)
  have hne : 1+conj x*x ≠ 0 := by rw [he1]; norm_num
  have hpt : port (conj x*x) = 0 := by rw [he1,port_one]
  have hdp : DifferentiableAt ℂ (fun v => port (conj x*v)) x :=
    (port_diff hne).comp x ((hasDerivAt_id' x).differentiableAt.const_mul (conj x))
  have hda := hdc.differentiableAt (isOpen_ball.mem_nhds (by rw [hpt]; exact mem_ball_self hs0 :
    port (conj x*x) ∈ ball 0 s))
  apply (hda.comp x hdp).congr_of_eventuallyEq
  have hc1 : Continuous (fun v => 1+conj x*v) := by fun_prop
  filter_upwards [hc1.continuousAt.eventually_ne hne,
    (continuousAt_const.sub hdp.continuousAt).eventually_ne
      (by rw [hpt,sub_zero]; exact I_ne_zero : I-port (conj x*x) ≠ 0)]
    with v hv hv' using doubled_coord G hx hv hv'

namespace Atlas
variable (A : Atlas)

def reflected (z : ℂ) := if ‖z‖ ≤ 1 then A.ext z else rev (A.ext (rev z))

lemma refl_in {z : ℂ} (hz : z ∈ A.U) : A.reflected z = A.inn z := by
  rw [reflected,ite_eq_left (in_disk.mp (A.sub hz)).le,A.ext_in hz]

lemma refl_diff_in {z : ℂ} (hz : z ∈ A.U) : DifferentiableAt ℂ A.reflected z := by
  apply (A.in_diff hz).congr_of_eventuallyEq
  filter_upwards [A.op.mem_nhds hz] with w hw using A.refl_in hw

lemma refl_out {z : ℂ} (h : z ≠ 0) (hz : rev z ∈ A.U) : A.reflected z = rev (A.inn (rev z)) := by
  have hs := in_disk.mp (A.sub hz)
  rw [norm_rev] at hs
  rw [reflected,ite_eq_right (not_le.mpr ((inv_lt_one₀ (norm_pos_iff.mpr h)).mp hs)),A.ext_in hz]

lemma refl_diff_out {z : ℂ} (hn : z ≠ 0) (hz : rev z ∈ A.U) (hp : A.inn (rev z) ≠ 0) :
    DifferentiableAt ℂ A.reflected z := by
  have hd := (A.in_diff hz).comp (conj z)
    (differentiableAt_inv (by simpa using hn : conj z ≠ 0) (𝕜 := ℂ))
  have dc := hd.conj_conj
  rw [starRingEnd_self_apply] at dc
  have hs : (1:ℝ) < ‖z‖ := (inv_lt_one₀ (norm_pos_iff.mpr hn)).mp
    (by rw [← norm_rev]; exact in_disk.mp (A.sub hz))
  have ht : ContinuousAt rev z := Complex.continuous_conj.continuousAt.inv₀
    (by simpa using hn : conj z ≠ 0)
  apply (dc.inv (by simpa [rev] using hp)).congr_of_eventuallyEq
  filter_upwards [ht.eventually (A.op.mem_nhds hz), continuous_norm.continuousAt.eventually
    (lt_mem_nhds hs)] with w hw hw'
  rw [reflected,ite_eq_right (not_le.mpr hw'),A.ext_in hw]
  rfl

lemma cap_norm {x : ℂ} (hx : x ∈ circ) {r : ℝ} (hr : 0 < r)
    (hs : ball x (2*r) ∩ disk ⊆ A.U) : ‖A.reflected x‖ = 1 := by
  obtain ⟨g,_,_,he,hm⟩ := A.cap_extension hx hr hs
  have hc : x ∈ closure disk := by
    rw [disk,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,on_circ.mp hx]
  rw [reflected,ite_eq_left (on_circ.mp hx).le,he ⟨mem_ball_self hr,hc⟩]
  exact hm _ ⟨mem_ball_self hr,hx⟩

set_option maxHeartbeats 500000 in
lemma cap_holo {x : ℂ} (hx : x ∈ circ) {r : ℝ} (hr : 0 < r)
    (hs : ball x (2*r) ∩ disk ⊆ A.U) : DifferentiableAt ℂ A.reflected x := by
  obtain ⟨g,hg,_,he,hm⟩ := A.cap_extension hx hr hs
  have hfx : x ≠ A.out 0 := ne_of_apply_ne norm (by
    rw [on_circ.mp hx]; exact (in_disk.mp (A.sub (A.outTo zero_disk))).ne')
  obtain ⟨s,hs0,hs'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x hr) (eventually_ne_nhds hfx))
  have sm : ball x s ⊆ ball x r := fun _ hw => (hs' hw).1
  have su : ball x s ∩ disk ⊆ A.U := fun w hw =>
    hs ⟨ball_subset_ball (by linarith : r ≤ 2*r) (sm hw.1),hw.2⟩
  apply doubled_holo hx hs0 hg (he.mono (inter_subset_inter sm (Subset.refl _)))
    (fun w hw => hm _ ⟨sm hw.1,hw.2⟩)
  · intro w hw
    apply (A.in_diff (su hw)).congr_of_eventuallyEq
    filter_upwards [A.op.mem_nhds (su hw)] with v hv using A.ext_in hv
  · intro w hw
    rw [A.ext_in (su hw)]
    exact fun e => (hs' hw.1).2 ((A.right _ (su hw)).symm.trans (congrArg A.out e))

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

Small hulls localized at the point 1. A circle of inversion around 1
reduces the capacity expansion to Schwarz estimates on a fixed disk.
-/
open Set Metric Filter Complex
open scoped Topology ComplexConjugate
namespace Conjectures.BrownianBuriedPoints.ReunionAux
noncomputable section

structure Hull (r : ℝ) extends Atlas where
  pos : 0 < r
  small : r < 1/2
  center : out 0 = 0
  scale : ℝ
  scale_pos : 0 < scale
  normalized : deriv inn 0 = (scale:ℂ)
  covers : ∀ z ∈ disk, r/2 < ‖z-1‖ → z ∈ U

namespace Hull
variable {r : ℝ} (A : Hull r)

lemma zero_mem : 0 ∈ A.U := by simpa only [A.center] using A.outTo zero_disk

lemma at_zero : A.inn 0 = 0 := by simpa only [A.center] using A.left 0 zero_disk

lemma scale_ge : 1 ≤ A.scale := by
  have h := A.deriv_inv A.zero_mem
  rw [A.at_zero,A.normalized,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos A.scale_pos] at h
  have hd : ‖deriv A.out 0‖ ≤ 1 := by
    have hs := norm_deriv_le_div_of_mapsTo_ball A.dOut (R₂ := 1)
      (fun w hw => by rw [A.center]; exact ball_subset_closedBall (A.sub (A.outTo hw)))
      zero_lt_one
    simpa using hs
  exact h.ge.trans (mul_le_of_le_one_left A.scale_pos.le hd)

lemma small_ball : ball (0:ℂ) (1-r) ⊆ A.U := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  refine A.covers z (in_disk.mpr (by linarith [A.pos])) ?_
  have ht := norm_sub_norm_le (1:ℂ) z
  rw [norm_sub_rev,norm_one] at ht
  linarith [A.pos]

lemma far_cap {z : ℂ} (hz : r < ‖z-1‖) : ∃ s : ℝ, 0 < s ∧ ball z (2*s) ∩ disk ⊆ A.U := by
  refine ⟨r/4,by linarith [A.pos],?_⟩
  rintro w ⟨hw,hd⟩
  apply A.covers w hd
  rw [mem_ball,dist_comm,dist_eq_norm_sub] at hw
  linarith [norm_sub_le_norm_sub_add_norm_sub z w 1]

include A in
lemma far_rev {z : ℂ} (hne : z ≠ 0) (hz : r < ‖z-1‖) : r/2 < ‖rev z - 1‖ := by
  have h : rev z - 1 = conj ((1-z)/z) := by
    rw [rev,map_div₀,map_sub,map_one]
    have : conj z ≠ 0 := by simpa using hne
    field_simp
  rw [h,norm_conj,norm_div,norm_sub_rev,lt_div_iff₀ (norm_pos_iff.mpr hne)]
  have ht : ‖z‖ ≤ ‖z-1‖+1 := by simpa using norm_sub_le_norm_sub_add_norm_sub z 1 0
  have hp := A.pos
  nlinarith [A.small]

lemma outer_mem {z : ℂ} (hz : r < ‖z-1‖) (ho : 1 < ‖z‖) : rev z ∈ A.U := by
  have hn := norm_pos_iff.mp (zero_lt_one.trans ho)
  exact A.covers _ (in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ ho))
    (A.far_rev hn hz)

lemma rev_nz {z : ℂ} (hz : rev z ∈ A.U) (hn : z ≠ 0) : A.inn (rev z) ≠ 0 := by
  intro e
  have ht := A.in_inj hz A.zero_mem (e.trans A.at_zero.symm)
  simp [rev,hn] at ht

lemma refl_holo : DifferentiableOn ℂ A.reflected {z | r < ‖z-1‖} := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · exact A.refl_diff_in (A.covers _ (in_disk.mpr h) ((half_lt_self A.pos).trans hz))
  · obtain ⟨s,hp,hs⟩ := A.far_cap hz
    exact A.cap_holo (on_circ.mpr h) hp hs
  · have hm := A.outer_mem hz h
    have hn := norm_pos_iff.mp (zero_lt_one.trans h)
    exact A.refl_diff_out hn hm (A.rev_nz hm hn)

def F := dslope A.reflected 0

lemma F_zero : A.F 0 = A.scale := by
  have he : A.reflected =ᶠ[𝓝 (0:ℂ)] A.inn := by
    filter_upwards [A.op.mem_nhds A.zero_mem] with w hw using A.refl_in hw
  rw [F,dslope_same,he.deriv_eq,A.normalized]

lemma F_val {z : ℂ} (hz : z ≠ 0) : A.F z = A.reflected z / z := by
  rw [F,dslope_of_ne _ hz,slope_def_field,A.refl_in A.zero_mem,A.at_zero,sub_zero,sub_zero]

lemma F_holo {z : ℂ} (hz : r < ‖z-1‖) : DifferentiableAt ℂ A.F z := by
  have ho : IsOpen {z : ℂ | r < ‖z-1‖} :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  have h0 : (0:ℂ) ∈ {z : ℂ | r < ‖z-1‖} := by
    simpa using (show r < 1 by linarith [A.small])
  exact ((differentiableOn_dslope (ho.mem_nhds h0)).mpr A.refl_holo).differentiableAt
    (ho.mem_nhds hz)

lemma F_in {z : ℂ} (hz : z ∈ A.U) : 1 ≤ ‖A.F z‖ := by
  by_cases he : z = 0
  · rw [he,A.F_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.scale_pos]
    exact A.scale_ge
  rw [A.F_val he,A.refl_in hz,norm_div,one_le_div (norm_pos_iff.mpr he)]
  exact A.schwarz_center A.center hz

lemma F_rev {z : ℂ} (hz : rev z ∈ A.U) (hn : z ≠ 0) : A.F z = rev (A.F (rev z)) := by
  have hn' : rev z ≠ 0 := by simp [rev,hn]
  rw [A.F_val hn,A.F_val hn',A.refl_out hn hz,A.refl_in hz]
  simp [rev,div_eq_mul_inv,mul_comm]

lemma scale_le : A.scale ≤ 1/(1-r) := by
  have hp : 0 < 1-r := by linarith [A.small]
  have hd := norm_deriv_le_div_of_mapsTo_ball (A.dIn.mono A.small_ball)
    (R₂ := 1) (fun w hw => by rw [A.at_zero]; exact ball_subset_closedBall (A.inTo
      (A.small_ball hw))) hp
  rwa [A.normalized,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.scale_pos] at hd

lemma F_bound {z : ℂ} (hz : r < ‖z-1‖) : ‖A.F z‖ ≤ 1/(1-r) := by
  have hp : 0 < 1-r := by linarith [A.small]
  have he : 1 ≤ 1/(1-r) := A.scale_ge.trans A.scale_le
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hu := A.covers z (in_disk.mpr h) ((half_lt_self A.pos).trans hz)
    rcases lt_or_ge ‖z‖ (1-r) with hd|hd
    · apply norm_dslope_le_div_of_mapsTo_ball (f := A.reflected)
        (fun _ hw => (A.refl_diff_in (A.small_ball hw)).differentiableWithinAt) ?_
        (by rwa [mem_ball,dist_zero_right])
      intro w hw
      rw [A.refl_in A.zero_mem,A.at_zero,A.refl_in (A.small_ball hw)]
      exact ball_subset_closedBall (A.inTo (A.small_ball hw))
    rw [A.F_val (norm_pos_iff.mp (hp.trans_le hd)),A.refl_in hu,norm_div]
    exact div_le_div₀ zero_le_one (in_disk.mp (A.inTo hu)).le hp hd
  · obtain ⟨s,hp',hs⟩ := A.far_cap hz
    rw [A.F_val (norm_pos_iff.mp (by rw [h]; norm_num)),norm_div,
      A.cap_norm (on_circ.mpr h) hp' hs,h,div_one]
    exact he
  · have hm := A.outer_mem hz h
    rw [A.F_rev hm (norm_pos_iff.mp (zero_lt_one.trans h)),norm_rev]
    exact (inv_le_one_of_one_le₀ (A.F_in hm)).trans he

def H (w : ℂ) := if w = 0 then (A.scale:ℂ)⁻¹ else A.F (1+r/w)
lemma H_zero : A.H 0 = (A.scale:ℂ)⁻¹ := by simp [H]
lemma H_pin : A.H (-(r:ℂ)) = A.scale := by
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.pos.ne'
  simp [H,hr,A.F_zero]

include A in
lemma H_far {w : ℂ} (hw : w ∈ disk) (hn : w ≠ 0) : r < ‖1+(r:ℂ)/w-1‖ := by
  rw [add_sub_cancel_left,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.pos,
    lt_div_iff₀ (norm_pos_iff.mpr hn)]
  exact mul_lt_of_lt_one_right A.pos (in_disk.mp hw)

lemma H_bound {w : ℂ} (hw : w ∈ disk) : ‖A.H w‖ ≤ 1/(1-r) := by
  by_cases hn : w = 0
  · rw [hn,A.H_zero,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.scale_pos]
    exact (inv_le_one_of_one_le₀ A.scale_ge).trans (A.scale_ge.trans A.scale_le)
  rw [H,ite_eq_right hn]
  exact A.F_bound (A.H_far hw hn)

lemma H_diff0 : DifferentiableAt ℂ A.H 0 := by
  let p : ℂ → ℂ := fun w => w / (w+r)
  have hr : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.pos.ne'
  have hp : p 0 = 0 := by simp [p]
  have hd : DifferentiableAt ℂ p 0 := by unfold p; fun_prop (disch := simp [A.pos.ne'])
  have hd' : DifferentiableAt ℂ (A.F ∘ p) 0 :=
    (A.F_holo (by rw [hp]; simpa using (show r < 1 by linarith [A.small]))).comp 0 hd
  have hfn : A.F (p 0) ≠ 0 := by rw [hp,A.F_zero]; exact ofReal_ne_zero.mpr A.scale_pos.ne'
  have hh := hd'.conj_conj
  rw [map_zero] at hh
  apply (hh.inv (by simpa using hfn)).congr_of_eventuallyEq
  have he : ContinuousAt (fun w => p (conj w)) 0 := by
    exact (show ContinuousAt p (conj 0) by rw [map_zero]; exact hd.continuousAt).comp
      Complex.continuous_conj.continuousAt
  filter_upwards [he.eventually (A.op.mem_nhds (by simpa only [map_zero,hp] using A.zero_mem)),
    (continuousAt_id.add continuousAt_const).eventually_ne
      (show id (0:ℂ) + (r:ℂ) ≠ 0 by simpa using A.pos.ne')] with w hw hn
  by_cases hw0 : w = 0
  · simp [hw0,A.H_zero,hp,A.F_zero]
  have hn' : 1+(r:ℂ)/w = (w+r)/w := by rw [add_div,div_self hw0]
  have hev : rev (1+(r:ℂ)/w) = p (conj w) := by simp [hn',p,rev]
  have hnz : 1+(r:ℂ)/w ≠ 0 := by rw [hn']; exact div_ne_zero hn hw0
  rw [H,ite_eq_right hw0,A.F_rev (by rwa [hev]) hnz,hev]
  rfl

lemma H_holo : DifferentiableOn ℂ A.H disk := by
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  by_cases hn : w = 0
  · rw [hn]; exact A.H_diff0
  have hd : DifferentiableAt ℂ (fun v : ℂ => 1 + (r:ℂ)/v) w := by fun_prop
  apply ((A.F_holo (A.H_far hw hn)).comp w hd).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hn] with v hv
  exact ite_eq_right hv

end Hull

lemma one_sided_schwarz {f : ℂ → ℂ} {M b : ℝ} (hb : b < M)
    (hd : DifferentiableOn ℂ f disk) (hf : ∀ z ∈ disk, (f z).re ≤ M)
    (h0 : f 0 = (b:ℂ)) {w : ℂ} (hw : ‖w‖ < 1/2) :
    ‖f w-f 0‖ ≤ 4*(M-b)*‖w‖ := by
  let g := fun z => ((f z - (b:ℂ)) / (((2*M-b:ℝ):ℂ)-f z))
  have hn (z : ℂ) (hz : z ∈ disk) : ((2*M-b:ℝ):ℂ)-f z ≠ 0 := by
    have hs : 0 < (((2*M-b:ℝ):ℂ)-f z).re := by
      rw [Complex.sub_re,Complex.ofReal_re]
      linarith [hf z hz]
    exact ne_of_apply_ne Complex.re (by rw [Complex.zero_re]; exact hs.ne')
  have hg : DifferentiableOn ℂ g disk := by
    intro z hz
    exact ((hd z hz).sub_const _).div ((hd z hz).const_sub _) (hn z hz)
  have hm : MapsTo g disk (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right,show g z = _ / _ from rfl,norm_div,
      div_le_one (norm_pos_iff.mpr (hn z hz))]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr (hf z hz))]
  have hw' := norm_le_norm_of_mapsTo_ball hg hm (by simp [g,h0]) (by linarith : ‖w‖ < 1)
  unfold g at hw'
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn w (in_disk.mpr (by linarith))))] at hw'
  have hu : ‖((2*M-b:ℝ):ℂ)-f w‖ ≤ 2*(M-b)+‖f w-(b:ℂ)‖ := by
    have hi : ((2*M-b:ℝ):ℂ)-f w = ((2*(M-b):ℝ):ℂ)-(f w-(b:ℂ)) := by push_cast; ring
    rw [hi]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 2*(M-b))]
  have ht := hw'.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg w))
  rw [h0]
  nlinarith [mul_le_mul_of_nonneg_right hw.le (norm_nonneg (f w-(b:ℂ)))]

lemma dslope_id (f : ℂ → ℂ) (w : ℂ) : f w = f 0 + w*dslope f 0 w := by
  have h := sub_smul_dslope f 0 w
  rw [sub_zero,smul_eq_mul] at h
  linear_combination -h

namespace Hull
variable {r : ℝ} (A : Hull r)

lemma inv_scale : 1-r ≤ A.scale⁻¹ := by
  rw [← one_div,le_div_iff₀ A.scale_pos,mul_comm]
  exact (le_div_iff₀ (by linarith [A.small] : 0 < 1-r)).mp A.scale_le

lemma variation {w : ℂ} (hw : ‖w‖ < 1/2) : ‖A.H w - A.H 0‖ ≤ 12*r*‖w‖ := by
  have h1 : 1 < 1/(1-r) := (one_lt_div (by linarith [A.small] : 0 < 1-r)).mpr
    (by linarith [A.pos])
  have hs := one_sided_schwarz ((inv_le_one_of_one_le₀ A.scale_ge).trans_lt h1)
    A.H_holo (fun w hw => (re_le_norm _).trans (A.H_bound hw))
    (by rw [A.H_zero,Complex.ofReal_inv]) hw
  have ht : 1/(1-r) ≤ 1+2*r := by
    rw [div_le_iff₀ (by linarith [A.small] : 0 < 1-r)]
    nlinarith [A.pos,A.small]
  exact hs.trans (mul_le_mul_of_nonneg_right (by linarith [A.inv_scale]) (norm_nonneg _))

def tau := A.scale - 1

lemma tau_nonneg : 0 ≤ A.tau := sub_nonneg.mpr A.scale_ge

lemma tau_le : A.tau ≤ 12*r^2 := by
  have hv := A.variation (w := -(r:ℂ))
    (by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.pos]; exact A.small)
  rw [A.H_pin,A.H_zero,← Complex.ofReal_inv,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.pos] at hv
  unfold tau
  nlinarith [le_abs_self (A.scale-A.scale⁻¹),inv_le_one_of_one_le₀ A.scale_ge]

lemma slope_bound {w : ℂ} (hw : ‖w‖ < 1/2) : ‖dslope A.H 0 w‖ ≤ 12*r := by
  have hr := A.pos
  have hs : ball (0:ℂ) (1/2) ⊆ disk := ball_subset_ball (by norm_num)
  have hb : MapsTo A.H (ball 0 (1/2)) (closedBall (A.H 0) (6*r)) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (A.variation hz).trans (by nlinarith)
  have ht := norm_dslope_le_div_of_mapsTo_ball (A.H_holo.mono hs) hb
    (by rwa [mem_ball,dist_zero_right] : w ∈ ball 0 (1/2))
  linarith

lemma slope_variation {w : ℂ} (hw : ‖w‖ < 1/2) :
    ‖dslope A.H 0 w - dslope A.H 0 0‖ ≤ 48*r*‖w‖ := by
  have hs : ball (0:ℂ) (1/2) ⊆ disk := ball_subset_ball (by norm_num)
  have hd := (differentiableOn_dslope (ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1/2))).mpr
    (A.H_holo.mono hs)
  have hb : MapsTo (dslope A.H 0) (ball 0 (1/2)) (closedBall (dslope A.H 0 0) (24*r)) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_closedBall,dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [A.slope_bound hz, A.slope_bound (w := 0) (by norm_num)])
  have ht := dist_le_div_mul_dist_of_mapsTo_ball hd hb
    (by rwa [mem_ball,dist_zero_right] : w ∈ ball 0 (1/2))
  rw [dist_zero_right,dist_eq_norm_sub] at ht
  linarith

lemma slope_pin {w : ℂ} (hw : ‖w‖ < 1/2) :
    ‖dslope A.H 0 w - dslope A.H 0 (-r)‖ ≤ 48*r*(‖w‖+r) := by
  have he : ‖-(r:ℂ)‖ = r := by
    rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos A.pos]
  have h := A.slope_variation (w := -(r:ℂ)) (he.trans_lt A.small)
  rw [he,norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (dslope A.H 0 0) _).trans
    (by linarith [A.slope_variation hw])

lemma inverse_error : ‖(A.scale:ℂ)⁻¹ - 1 + (A.tau:ℂ)‖ ≤ 144*r^3 := by
  have hs : A.scale ≠ 0 := A.scale_pos.ne'
  have hx : A.scale⁻¹-1+A.tau = A.tau^2/A.scale := by unfold tau; field_simp; ring
  rw [← Complex.ofReal_inv,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,hx,abs_of_nonneg (div_nonneg (sq_nonneg _) A.scale_pos.le)]
  apply (div_le_self (sq_nonneg _) A.scale_ge).trans
  apply (pow_le_pow_left₀ A.tau_nonneg A.tau_le 2).trans
  have hr := pow_nonneg A.pos.le 3
  nlinarith [mul_le_of_le_one_right hr (by linarith [A.small] : r ≤ 1)]

lemma H_explicit (t : ℂ) :
    A.H (-(r:ℂ)*t) - (1+(A.tau:ℂ)*(2*t-1)) =
      (1-t)*((A.scale:ℂ)⁻¹-1+(A.tau:ℂ)) +
      (-(r:ℂ)*t)*(dslope A.H 0 (-(r:ℂ)*t) - dslope A.H 0 (-(r:ℂ))) := by
  have hp := dslope_id A.H (-(r:ℂ))
  have hw := dslope_id A.H (-(r:ℂ)*t)
  rw [A.H_pin,A.H_zero] at hp
  rw [A.H_zero] at hw
  rw [hw,tau,Complex.ofReal_sub,Complex.ofReal_one]
  linear_combination -t*hp

lemma expansion {z : ℂ} {L : ℝ} (hz : z ≠ 1) (hL : ‖(1-z)⁻¹‖ ≤ L) (hl : r*L < 1/2) :
    ‖A.F z - (1+(A.tau:ℂ)*((1+z)/(1-z)))‖ ≤ (144+48*L)*(1+L)*r^3 := by
  let t := (1-z)⁻¹
  let w := -(r:ℂ)*t
  have hL0 := (norm_nonneg _).trans hL
  have hr := A.pos
  have hz' : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : ‖w‖ ≤ r*L := by
    unfold w
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hL hr.le
  have hn : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne'))
    (inv_ne_zero hz')
  have hw : A.H w = A.F z := by
    rw [H,ite_eq_right hn]
    congr 1
    have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    unfold w t
    field_simp
    ring
  have hid : (1+z)/(1-z) = 2*t-1 := by unfold t; field_simp; ring
  rw [← hw,hid,A.H_explicit t]
  have ht : ‖1-t‖ ≤ 1+L := (norm_sub_le _ _).trans (by rw [norm_one]; gcongr)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  have h2 := mul_le_mul ht A.inverse_error (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul h1 (A.slope_pin (h1.trans_lt hl)) (norm_nonneg _) (by positivity)
  apply (add_le_add h2 h3).trans
  calc
    _ ≤ (1+L)*(144*r^3)+(r*L)*(48*r*(r*L+r)) := by gcongr
    _ = _ := by ring

end Hull
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end

section

/-
SPDX-License-Identifier: Apache-2.0

An arc is free if approach to it from inside forces the image modulus
to tend to one. A peaked rational function bounds the boundary derivative
of the embedding. No boundary simplicity assumptions on other arcs
are needed.
-/

open Set Metric Filter Complex
open scoped Topology ComplexConjugate NNReal
namespace Conjectures.BrownianBuriedPoints.ReunionAux
open OrderedVisitsKoebe
noncomputable section

def Free (f : ℂ → ℂ) (x : ℂ) :=
  Tendsto (fun z => ‖f z‖) (𝓝[disk] x) (𝓝 1)

lemma max_disk {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g disk)
    (hb : ∀ x ∈ circ, ∀ C : ℝ, 1 < C → ∀ᶠ z in 𝓝[disk] x, ‖g z‖ ≤ C)
    {z : ℂ} (hz : z ∈ disk) : ‖g z‖ ≤ 1 := by
  by_contra! hh
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  let s := disk ∩ {x | c < ‖g x‖}
  have ho : IsOpen s := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hg⟩
    exact inter_mem (open_disk.mem_nhds hx)
      ((hd.continuousOn.continuousAt (open_disk.mem_nhds hx)).norm.eventually (lt_mem_nhds hg))
  have hs : closure s ⊆ disk := by
    intro x hx
    by_contra hx'
    have hu := closure_mono (show s ⊆ disk from inter_subset_left) hx
    rw [disk,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right] at hu
    have hxc := on_circ.mpr (le_antisymm hu (not_lt.mp (mt in_disk.mpr hx')))
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx {w | w ∈ disk → ‖g w‖ ≤ c}
      (eventually_nhdsWithin_iff.mp (hb x hxc c hc))
    exact (not_lt.mpr (hy hy'.1)) hy'.2
  have hm : ∀ w ∈ frontier s, ‖g w‖ ≤ c := by
    intro w hw
    by_contra! h
    exact hw.2 (ho.interior_eq.symm ▸ (show w ∈ s from ⟨hs hw.1,h⟩))
  have hr := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset
    (show s ⊆ ball (0:ℂ) 1 from inter_subset_left))
    ⟨hd.mono inter_subset_left,hd.continuousOn.mono hs⟩ hm
    (subset_closure (show z ∈ s from ⟨hz,hc'⟩))
  exact not_le.mpr hc' hr

def peak (s : ℝ) (x z : ℂ) := (s:ℂ)/((1+(s:ℂ))*x-z)

lemma peak_lower {x z : ℂ} {s : ℝ} (hx : x ∈ circ) (hs : 0 < s) (hz : z ∈ disk) :
    s < ‖(1+(s:ℂ))*x-z‖ := by
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [norm_mul,on_circ.mp hx,mul_one,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  linarith [in_disk.mp hz]

lemma peak_upper {x z : ℂ} {s : ℝ} (hx : x ∈ circ) (hs : 0 < s) (hz : z ∈ disk) :
    ‖peak s x z‖ ≤ 1 := by
  have h := peak_lower hx hs hz
  rw [peak,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    div_le_one (hs.trans h)]
  exact h.le

lemma peak_control {f : ℂ → ℂ} {x : ℂ} {s a R : ℝ} (hx : x ∈ circ)
    (hs : 0 < s) (ha : 0 < a) (hr : s+s/a < R)
    (hd : DifferentiableOn ℂ f disk) (hn : ∀ w ∈ disk, a ≤ ‖f w‖)
    (hf : ∀ y ∈ circ, dist y x < R → Free f y)
    {z : ℂ} (hz : z ∈ disk) : ‖peak s x z‖ ≤ ‖f z‖ := by
  have hp : ∀ w ∈ disk, 0 < ‖f w‖ := fun _ hw => ha.trans_le (hn _ hw)
  let g : ℂ → ℂ := fun w => peak s x w / f w
  have hg : DifferentiableOn ℂ g disk := by
    intro w hw
    have h1 := norm_pos_iff.mp (hs.trans (peak_lower hx hs hw))
    have h2 := norm_pos_iff.mp (hp w hw)
    exact ((differentiableWithinAt_const _).div ((differentiableWithinAt_fun_id).const_sub _)
      h1).div (hd w hw) h2
  have hb : ∀ y ∈ circ, ∀ C : ℝ, 1 < C → ∀ᶠ w in 𝓝[disk] y, ‖g w‖ ≤ C := by
    intro y hy C hC
    by_cases hyx : dist y x < R
    · have he : 1/C < 1 := (div_lt_one (by linarith : 0 < C)).mpr hC
      filter_upwards [(hf y hy hyx).eventually (lt_mem_nhds he),
        self_mem_nhdsWithin] with w hw hw'
      have h : 1/C < ‖f w‖ := hw
      rw [show g w = peak s x w / f w from rfl,norm_div,div_le_iff₀ (hp w hw'),mul_comm]
      exact (peak_upper hx hs hw').trans ((div_lt_iff₀ (by linarith : 0 < C)).mp h).le
    · have h : s+s/a < dist y x := hr.trans_le (not_lt.mp hyx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((continuous_id.dist continuous_const).continuousAt.eventually (lt_mem_nhds h)),
        self_mem_nhdsWithin] with w hw hw'
      apply le_trans _ hC.le
      rw [show g w = peak s x w / f w from rfl,norm_div,div_le_one (hp w hw')]
      apply le_trans _ (hn w hw')
      have hw1 : s+s/a < ‖x-w‖ := by
        rw [← dist_eq_norm_sub,dist_comm]; exact hw
      have hdw := norm_sub_le_norm_sub_add_norm_sub x ((1+(s:ℂ))*x) w
      rw [show x-(1+(s:ℂ))*x = -(s:ℂ)*x by ring,norm_mul,norm_neg,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,on_circ.mp hx] at hdw
      rw [peak,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
        div_le_iff₀ (hs.trans (peak_lower hx hs hw')),mul_comm,← div_le_iff₀ ha]
      linarith
  have ht := max_disk hg hb hz
  rwa [show g z = peak s x z / f z from rfl,norm_div,div_le_one (hp z hz)] at ht

lemma disk_deriv {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f disk) (hf : MapsTo f disk disk)
    {z : ℂ} (hz : z ∈ disk) : (1-‖z‖)*‖deriv f z‖ ≤ 1-‖f z‖^2 := by
  have hs : ball z (1-‖z‖) ⊆ disk := by
    intro w hw
    rw [mem_ball,← dist_zero_right z] at hw
    exact mem_ball.mpr (by linarith [dist_triangle w z 0])
  have h1 := in_disk.mp (hf hz)
  have h2 : 0 < 1-‖f z‖^2 := by nlinarith [norm_nonneg (f z)]
  have h3 := sub_pos.mpr (in_disk.mp hz)
  let m := diskMobius (-f z)
  have hm : ‖-f z‖ < 1 := by rwa [norm_neg]
  have hd' : DifferentiableOn ℂ (m ∘ f) (ball z (1-‖z‖)) := by
    intro w hw
    exact ((diskMobius_hasDerivAt hm (in_disk.mp (hf (hs hw)))).differentiableAt.comp w (hd.differentiableAt (open_disk.mem_nhds (hs hw)))).differentiableWithinAt
  have ht := norm_deriv_le_div_of_mapsTo_ball hd' (R₂ := 1)
    (fun w hw => by
      rw [show (m ∘ f) z = 0 by simp [m,diskMobius]]
      exact ball_subset_closedBall (diskMobius_mem_ball hm (in_disk.mp (hf (hs hw))))) h3
  have hdm := diskMobius_hasDerivAt hm h1
  have he : 1+conj (-f z)*f z = ((1-‖f z‖^2:ℝ):ℂ) := by
    rw [map_neg,neg_mul,mul_comm _ (f z),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    ring
  unfold m at ht
  rw [deriv_comp z hdm.differentiableAt (hd.differentiableAt (open_disk.mem_nhds hz)),
    hdm.deriv,he,norm_neg,norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos h2] at ht
  field_simp at ht
  linarith

lemma peak_defect {f : ℂ → ℂ} {x : ℂ} {s a R : ℝ} (hx : x ∈ circ)
    (hs : 0 < s) (ha : 0 < a) (hr : s+s/a < R)
    (hd : DifferentiableOn ℂ f disk) (hn : ∀ w ∈ disk, a ≤ ‖f w‖)
    (hf : ∀ y ∈ circ, dist y x < 4*R → Free f y)
    {z : ℂ} (hz : z ∈ disk) (hz' : z ∈ ball x R) (hne : z ≠ 0) :
    1-‖f z‖ ≤ (1-‖z‖)/s := by
  let q := z / (‖z‖:ℂ)
  have hp := norm_pos_iff.mpr hne
  have hq : q ∈ circ := by
    rw [on_circ,show q = _ / _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hp,div_self hp.ne']
  have hqz : z = (‖z‖:ℂ)*q := by unfold q; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  have hdist : dist q z = 1-‖z‖ := by
    rw [dist_eq_norm_sub,show q-z=(1-(‖z‖:ℂ))*q by
      rw [sub_mul,one_mul,← hqz],norm_mul,on_circ.mp hq,mul_one,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr (in_disk.mp hz))]
  have hdz : dist q z ≤ dist z x := by
    rw [hdist,dist_comm,dist_eq_norm_sub,← on_circ.mp hx]
    exact norm_sub_norm_le _ _
  have hv : ∀ y ∈ circ, dist y q < R → Free f y := by
    intro y hy hyq
    exact hf y hy (by linarith [mem_ball.mp hz',dist_triangle y q z,dist_triangle y z x,dist_nonneg (x := z) (y := x)])
  have h := peak_control hq hs ha hr hd hn hv hz
  have h0 := sub_pos.mpr (in_disk.mp hz)
  rw [peak,show (1+(s:ℂ))*q-z = ((s+(1-‖z‖):ℝ):ℂ)*q by push_cast; linear_combination -hqz,
    norm_div,norm_mul,on_circ.mp hq,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hs,abs_of_pos (by positivity)] at h
  have hw : 1-‖f z‖ ≤ (1-‖z‖)/(s+(1-‖z‖)) := by
    convert (sub_le_sub_left h 1) using 1
    field_simp; ring
  exact hw.trans (div_le_div_of_nonneg_left h0.le hs (by linarith))

lemma out_bound {f : ℂ → ℂ} {x : ℂ} {s a R : ℝ} (hx : x ∈ circ)
    (hs : 0 < s) (ha : 0 < a) (hr : s+s/a < R) (hr' : R < 1)
    (hd : DifferentiableOn ℂ f disk) (hn : ∀ w ∈ disk, a ≤ ‖f w‖)
    (hm : MapsTo f disk disk) (hf : ∀ y ∈ circ, dist y x < 4*R → Free f y)
    {z : ℂ} (hz : z ∈ disk) (hz' : z ∈ ball x R) : ‖deriv f z‖ ≤ 2/s := by
  have hne : z ≠ 0 := by
    intro he
    rw [he,mem_ball,dist_zero_left,on_circ.mp hx] at hz'
    exact (not_lt.mpr hr'.le) hz'
  have h := peak_defect hx hs ha hr hd hn hf hz hz' hne
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (in_disk.mp hz))
  apply (disk_deriv hd hm hz).trans
  rw [mul_div_assoc',mul_comm _ 2,mul_div_assoc]
  nlinarith [sq_nonneg (1-‖f z‖)]

lemma circ_closure {x : ℂ} (hx : x ∈ circ) : x ∈ closure disk := by
  rw [disk,closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right,on_circ.mp hx]

lemma circ_nb {x : ℂ} (hx : x ∈ circ) : (𝓝[disk] x).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (circ_closure hx)

lemma free_extension {f : ℂ → ℂ} {x : ℂ} (hx : x ∈ circ) {a R : ℝ}
    (ha : 0 < a) (hR : 0 < R) (hR' : R < 1)
    (hd : DifferentiableOn ℂ f disk) (hm : MapsTo f disk disk)
    (hn : ∀ w ∈ disk, a ≤ ‖f w‖) (hf : ∀ y ∈ circ, dist y x < 4*R → Free f y) :
    ∃ g : ℂ → ℂ, Continuous g ∧ EqOn (extendFrom disk f) g (ball x R ∩ closure disk)
      ∧ ∀ y ∈ ball x R ∩ circ, ‖g y‖ = 1 := by
  let s := (R/2)/(1+1/a)
  have hs : 0 < s := by unfold s; positivity
  have hr : s+s/a < R := by
    rw [show s+s/a = R/2 by unfold s; field_simp]
    linarith
  have hdf := fun w (hw : w ∈ disk) => hd.differentiableAt (open_disk.mem_nhds hw)
  have hl : LipschitzOnWith ⟨2/s,by positivity⟩ f (ball x R ∩ disk) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun _ hw => hdf _ hw.2)
      (fun _ hw => out_bound hx hs ha hr hR' hd hn hm hf hw.2 hw.1)
      ((convex_ball x R).inter (convex_ball _ _))
  obtain ⟨g,hg,he⟩ := hl.extend_finite_dimension
  have ht (y : ℂ) (hy : y ∈ ball x R) : Tendsto f (𝓝[disk] y) (𝓝 (g y)) := by
    apply (hg.continuous.continuousAt.continuousWithinAt (s := disk)).tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hy),self_mem_nhdsWithin]
      with w hw hw' using (he ⟨hw,hw'⟩).symm
  refine ⟨g,hg.continuous,fun y hy => extendFrom_eq hy.2 (ht y hy.1),?_⟩
  intro y hy
  have := circ_nb hy.2
  exact tendsto_nhds_unique (ht _ hy.1).norm (hf y hy.2 (by linarith [mem_ball.mp hy.1]))

namespace Atlas
variable (A : Atlas)

def full := doubled (extendFrom disk A.out)
def Omits (a : ℝ) := ∀ z ∈ disk, a ≤ ‖A.out z‖

lemma full_in {z : ℂ} (hz : z ∈ disk) : A.full z = A.out z := by
  rw [full,doubled,ite_eq_left (in_disk.mp hz).le,extendFrom_extends A.dOut.continuousOn _ hz]

lemma full_out {z : ℂ} (hz : 1 < ‖z‖) : A.full z = rev (A.out (rev z)) := by
  have hm : rev z ∈ disk := in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ hz)
  rw [full,doubled,ite_eq_right (not_le.mpr hz),extendFrom_extends A.dOut.continuousOn _ hm]

lemma full_holo {a R : ℝ} (ha : 0 < a) (hn : A.Omits a) (hR : 0 < R)
    (hR' : R < 1) (hf : ∀ y ∈ circ, dist y 1 < 8*R → Free A.out y) :
    DifferentiableOn ℂ A.full (ball 1 R) ∧
      ∀ z ∈ ball (1:ℂ) R, (‖A.full z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.full z‖ = 1 ↔ ‖z‖ = 1) := by
  suffices h : ∀ z ∈ ball (1:ℂ) R, DifferentiableAt ℂ A.full z ∧
      (‖A.full z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.full z‖ = 1 ↔ ‖z‖ = 1) from
    ⟨fun z hz => (h z hz).1.differentiableWithinAt,fun z hz => (h z hz).2⟩
  intro z hz
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hu := in_disk.mpr h
    have hh : ‖A.full z‖ < 1 := by rw [A.full_in hu]; exact in_disk.mp (A.sub (A.outTo hu))
    refine ⟨(A.out_diff hu).congr_of_eventuallyEq ?_,iff_of_true hh h,iff_of_false hh.ne h.ne⟩
    filter_upwards [open_disk.mem_nhds hu] with w hw using A.full_in hw
  · have hfree : ∀ y ∈ circ, dist y z < 4*R → Free A.out y := fun y hy hy' =>
      hf y hy (by linarith [mem_ball.mp hz,dist_triangle y z 1])
    obtain ⟨g,hg,he,hm⟩ := free_extension (on_circ.mpr h) ha hR hR' A.dOut
      (fun _ hw => A.sub (A.outTo hw)) hn hfree
    have hext : EqOn (extendFrom disk A.out) A.out disk := extendFrom_extends A.dOut.continuousOn
    have hh : ‖A.full z‖ = 1 := by
      rw [full,doubled,ite_eq_left h.le,he ⟨mem_ball_self hR,circ_closure (on_circ.mpr h)⟩]
      exact hm z ⟨mem_ball_self hR,on_circ.mpr h⟩
    refine ⟨doubled_holo (on_circ.mpr h) hR hg he hm ?_ ?_,
      iff_of_false (not_lt.mpr hh.ge) (not_lt.mpr h.ge),iff_of_true hh h⟩
    · intro v hv
      apply (A.out_diff hv.2).congr_of_eventuallyEq
      filter_upwards [open_disk.mem_nhds hv.2] with w hw using hext hw
    · intro v hv
      rw [hext hv.2]
      exact norm_pos_iff.mp (ha.trans_le (hn v hv.2))
  · have hm : rev z ∈ disk := in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h)
    have hp := ha.trans_le (hn _ hm)
    have hh : 1 < ‖A.full z‖ := by
      rw [A.full_out h,norm_rev,one_lt_inv₀ hp]
      exact in_disk.mp (A.sub (A.outTo hm))
    refine ⟨?_,iff_of_false (not_lt.mpr hh.le) (not_lt.mpr h.le),iff_of_false hh.ne' h.ne'⟩
    have hz' := norm_pos_iff.mp (zero_lt_one.trans h)
    have hd := (A.out_diff hm).comp (conj z)
      (differentiableAt_inv (by simpa using hz' : conj z ≠ 0) (𝕜 := ℂ))
    have dc := hd.conj_conj
    rw [starRingEnd_self_apply] at dc
    apply (dc.inv (by simpa [rev] using norm_pos_iff.mp hp)).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)]
       with w hw using A.full_out hw

lemma full_injective {R : ℝ} (hd : DifferentiableOn ℂ A.full (ball 1 R))
    (ht : ∀ z ∈ ball (1:ℂ) R, (‖A.full z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖A.full z‖ = 1 ↔ ‖z‖ = 1)) :
    InjOn A.full (ball 1 R) := by
  have hop {x : ℂ} (hx : x ∈ ball 1 R) (h : x ∈ circ) :
      𝓝 (A.full x) ≤ map A.full (𝓝 x) := by
    apply ((hd.analyticAt (isOpen_ball.mem_nhds hx)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    intro he
    obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp (circ_closure h) _ he
    have hu : A.full v = A.full x := hv
    rw [A.full_in hv'] at hu
    exact (in_disk.mp (A.sub (A.outTo hv'))).ne
      ((congrArg norm hu).trans ((ht x hx).2.mpr (on_circ.mp h)))
  intro x hx y hy he
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · have h1 := in_disk.mpr h
    have h2 := in_disk.mpr ((ht _ hy).1.mp (he ▸ (ht _ hx).1.mpr h))
    exact A.out_inj h1 h2 ((A.full_in h1).symm.trans (he.trans (A.full_in h2)))
  · have h1 := on_circ.mpr h
    have h2 := on_circ.mpr ((ht _ hy).2.mp (he ▸ (ht _ hx).2.mpr h))
    by_contra hne
    obtain ⟨s,t,hs,ht',hx',hy',hst⟩ := t2_separation hne
    have h3 : A.full '' (s ∩ ball 1 R) ∈ 𝓝 (A.full x) :=
      hop hx h1 (image_mem_map (inter_mem (hs.mem_nhds hx') (isOpen_ball.mem_nhds hx)))
    have h4 : A.full '' (t ∩ ball 1 R) ∈ 𝓝 (A.full y) :=
      hop hy h2 (image_mem_map (inter_mem (ht'.mem_nhds hy') (isOpen_ball.mem_nhds hy)))
    rw [he] at h3
    obtain ⟨z,⟨⟨v,hv,rfl⟩,⟨u,hu,he'⟩⟩,hz⟩ := mem_closure_iff_nhds.mp
      (circ_closure (on_circ.mpr ((ht y hy).2.mpr (on_circ.mp h2)))) _ (inter_mem h3 h4)
    have hv' := in_disk.mpr ((ht _ hv.2).1.mp (in_disk.mp hz))
    have hu' := in_disk.mpr ((ht _ hu.2).1.mp (by rw [he']; exact in_disk.mp hz))
    have huv := A.out_inj hu' hv' ((A.full_in hu').symm.trans (he'.trans (A.full_in hv')))
    exact disjoint_left.mp hst hv.1 (huv ▸ hu.1)
  · have h' : 1 < ‖y‖ := by
      rcases lt_trichotomy ‖y‖ 1 with h'|h'|h'
      · exact False.elim ((not_lt.mpr h.le) ((ht x hx).1.mp (by rw [he]; exact (ht _ hy).1.mpr h')))
      · exact False.elim (h.ne' ((ht x hx).2.mp (by rw [he]; exact (ht _ hy).2.mpr h')))
      exact h'
    rw [A.full_out h,A.full_out h'] at he
    have ht' := congrArg rev he
    rw [rev_rev,rev_rev] at ht'
    have hr := A.out_inj (in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h))
      (in_disk.mpr (by rw [norm_rev]; exact inv_lt_one_of_one_lt₀ h')) ht'
    simpa only [rev_rev] using congrArg rev hr

lemma full_deriv_lower (hd : DifferentiableAt ℂ A.full 1) (hv : ‖A.full 1‖ = 1)
    (hp : ‖A.out 0‖ ≤ 1/2) : 1/8 ≤ ‖deriv A.full 1‖ := by
  have ht : Tendsto (fun t : ℝ => ((1-t:ℝ):ℂ)) (𝓝[>] 0) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun t : ℝ => ((1-t:ℝ):ℂ)) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact show ((1-t:ℝ):ℂ) ≠ 1 by
      rw [← Complex.ofReal_one,Ne,Complex.ofReal_inj]; linarith [mem_Ioi.mp ht]
  have hk : A.K ≤ 8 := by
    unfold K
    rw [div_le_iff₀ (pow_pos (by linarith : 0 < 1-‖A.out 0‖) 2)]
    nlinarith
  apply ge_of_tendsto ((hd.hasDerivAt.tendsto_slope.comp ht).norm)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with t ht ht'
  have ht0 : 0 < t := ht
  have ht1 : t < 1 := ht'
  let z := ((1-t:ℝ):ℂ)
  have hz : ‖z‖ = 1-t := by
    rw [show z = _ from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hu := in_disk.mpr (hz.trans_lt (by linarith))
  have h := A.distance_bound (A.outTo hu)
  rw [A.left _ hu,hz] at h
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr (in_disk.mp (A.sub (A.outTo hu))).le)
  have hd' : 1 - ‖A.out z‖ ≤ ‖A.out z - A.full 1‖ := by
    rw [norm_sub_rev,← hv]; exact norm_sub_norm_le _ _
  have hd'' : ‖z-1‖ = t := by
    rw [show z-1 = -(t:ℂ) by unfold z; push_cast; ring,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos ht0]
  change 1/8 ≤ ‖slope A.full 1 z‖
  rw [slope_def_field,norm_div,A.full_in hu,hd'',le_div_iff₀ ht0]
  nlinarith

lemma outer_cap {a R : ℝ} (ha : 0 < a) (hn : A.Omits a)
    (hR : 0 < R) (hR' : R < 1) (hf : ∀ y ∈ circ, dist y 1 < 8*R → Free A.out y)
    (hh : A.full 1 = 1) (hp : ‖A.out 0‖ ≤ 1/2) :
    ball (1:ℂ) (R/32) ∩ disk ⊆ A.U := by
  obtain ⟨hd,ht⟩ := A.full_holo ha hn hR hR' hf
  have hi := A.full_injective hd ht
  have hd1 := hd.differentiableAt (ball_mem_nhds 1 hR)
  have hlow := A.full_deriv_lower hd1 (by rw [hh,norm_one]) hp
  let v := fun w : ℂ => 1+(R:ℂ)*w
  have hv0 : v 0 = 1 := by simp [v]
  have hv : MapsTo v disk (ball 1 R) := by
    intro w hw
    rw [mem_ball,dist_eq_norm_sub,show v w = 1+(R:ℂ)*w from rfl,add_sub_cancel_left,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_lt_of_lt_one_right hR (in_disk.mp hw)
  have hvi : InjOn v disk := by
    intro z _ w _ he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel he)
  have hvd : Differentiable ℂ v := by unfold v; fun_prop
  have h1 := koebe_quarter_ball_subset (hd.comp hvd.differentiableOn hv)
    (hi.comp hvi hv) zero_disk
  have hder : HasDerivAt v (R:ℂ) 0 := by
    simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add 1)
  rw [deriv_comp 0 (by rwa [hv0]) hder.differentiableAt,hder.deriv,Function.comp_apply,hv0,
    hh,norm_zero,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at h1
  rintro w ⟨hw,hw'⟩
  obtain ⟨z,hz,rfl⟩ := h1 (ball_subset_ball (by nlinarith) hw)
  have hz' : v z ∈ disk := in_disk.mpr ((ht (v z) (hv hz)).1.mp (in_disk.mp hw'))
  rw [Function.comp_apply,A.full_in hz']
  exact A.outTo hz'

end Atlas
end
end Conjectures.BrownianBuriedPoints.ReunionAux

end
