import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Defs

noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology
namespace CapRow

private theorem integ {s a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c < s) :
    (∫ x in Set.Icc a c, (1:ℝ)/(x*(s-x))) =
      (Real.log c - Real.log (s-c))/s - (Real.log a - Real.log (s-a))/s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hac]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => (Real.log x - Real.log (s-x))/s) ?_ ?_
  · intro x hx
    rw [Set.uIcc_of_le hac] at hx
    have hp := ha.trans_le hx.1
    have hq := sub_pos.mpr (hx.2.trans_lt hc)
    have hs : 0 < s := by linarith
    convert (((Real.hasDerivAt_log hp.ne').sub
      (((hasDerivAt_id' x).const_sub s).log hq.ne')).div_const s) using 1
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hac]
    refine ContinuousOn.div (f := fun _ : ℝ => (1:ℝ)) (g := fun x => x*(s-x)) continuousOn_const ?_ ?_
    · fun_prop
    · exact fun x hx => mul_ne_zero (ha.trans_le hx.1).ne' (sub_pos.mpr (hx.2.trans_lt hc)).ne'

private def lo (b x : ℝ) := min ((1-x)/2) (max x (1-b-x))
private def val (b x : ℝ) :=
  (Real.log (1-x-lo b x) - Real.log (lo b x)) / ((1-x)*x)

private theorem val_eq (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (1/10:ℝ) (1/2)) :
    inner b x / x = val b x := by
  obtain ⟨h1,h2⟩ := hx
  have hx0 : 0 < x := by linarith
  have hh : 1-x-(1-x)/2 = (1-x)/2 := by ring
  unfold inner cut val lo
  rw [min_eq_left (show (1-x)/2 ≤ 1 by linarith), ← max_assoc, max_eq_left hx0.le]
  rcases le_or_gt (max x (1-b-x)) ((1-x)/2) with h|h
  · rw [min_eq_right h, integ (hx0.trans_le (le_max_left _ _)) h (by linarith), hh]
    rw [div_mul_eq_div_div]
    ring
  · rw [Set.Icc_eq_empty_of_lt h, setIntegral_empty, min_eq_left h.le, hh]
    simp

theorem volume_zero : vol (1/3) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [val_eq _ hx]
  have h : (1-x)/2 ≤ max x (1-1/3-x) := by
    rcases le_total x (1/3) with h|h
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_left (by linarith)
  unfold val lo
  rw [min_eq_left h, show 1-x-(1-x)/2 = (1-x)/2 by ring]
  simp


private theorem bounds (b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (1/10:ℝ) (1/2)) :
    1/10 ≤ lo b x ∧ 1/10 ≤ 1-x-lo b x ∧ 1/20 ≤ (1-x)*x := by
  obtain ⟨h1,h2⟩ := hx
  refine ⟨le_min (by linarith) (le_max_of_le_left h1), ?_, ?_⟩
  · have h : lo b x ≤ (1-x)/2 := min_le_left _ _
    linarith
  · nlinarith

private theorem logb {a c : ℝ} (ha : 1/10 ≤ a) (hc : 1/10 ≤ c) :
    Real.log a - Real.log c ≤ 10 * |a-c| := by
  have ap : 0 < a := by linarith
  have cp : 0 < c := by linarith
  rw [← Real.log_div ap.ne' cp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos ap cp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ cp]
  nlinarith [le_abs_self (a-c), abs_nonneg (a-c)]

private theorem logabs {a c : ℝ} (ha : 1/10 ≤ a) (hc : 1/10 ≤ c) :
    |Real.log a - Real.log c| ≤ 10 * |a-c| := by
  rw [abs_le]
  have h := logb hc ha
  rw [abs_sub_comm] at h
  exact ⟨by linarith, logb ha hc⟩

private theorem lip {x : ℝ} (hx : x ∈ Set.Icc (1/10:ℝ) (1/2)) :
    LipschitzOnWith (Real.nnabs 400) (fun b => val b x) Set.univ := by
  refine LipschitzOnWith.of_dist_le_mul fun a _ c _ => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_pos (show (0:ℝ) < 400 by norm_num)]
  have H : |lo a x - lo c x| ≤ |a-c| := by
    unfold lo
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    rw [show 1-a-x-(1-c-x) = -(a-c) by ring, abs_neg]
  obtain ⟨ha,ha',hd⟩ := bounds a hx
  obtain ⟨hc,hc',_⟩ := bounds c hx
  have hp : 0 < (1-x)*x := by linarith
  have h := logabs ha' hc'
  rw [show 1-x-lo a x-(1-x-lo c x) = -(lo a x-lo c x) by ring, abs_neg] at h
  unfold val
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  nlinarith [logabs ha hc, mul_le_mul_of_nonneg_right hd (abs_nonneg (a-c))]

private theorem cont (b : ℝ) : ContinuousOn (val b) (Set.Icc (1/10:ℝ) (1/2)) := by
  have hl : Continuous (lo b) := by unfold lo; fun_prop
  unfold val
  have hc : Continuous (fun x => 1-x-lo b x) := by fun_prop
  have hd : Continuous (fun x : ℝ => (1-x)*x) := by fun_prop
  exact (hc.continuousOn.log (s := Set.Icc (1/10:ℝ) (1/2)) (fun x hx => by
    linarith [(bounds b hx).2.1])).sub (hl.continuousOn.log (fun x hx => by
      linarith [(bounds b hx).1])) |>.div hd.continuousOn (fun x hx => by
        change (1-x)*x ≠ 0
        linarith [(bounds b hx).2.2])

private def dv (b : ℝ) := (Set.Icc (1-2*b) ((1-b)/2)).indicator
  (fun x => (1:ℝ)/(x*(1-b-x))/b)

private theorem diff {b x : ℝ} (hb : 1/3 ≤ b) (hx : x ∈ Set.Icc (1/10:ℝ) (1/2))
    (hl : x ≠ 1-2*b) (hr : x ≠ (1-b)/2) :
    HasDerivAt (fun t => val t x) (dv b x) b := by
  have ct : Continuous (fun t : ℝ => 1-t-x) := by fun_prop
  unfold dv
  rcases lt_or_gt_of_ne hl with h|h
  · rw [Set.indicator_of_notMem (show x ∉ Set.Icc (1-2*b) ((1-b)/2) from fun H => h.not_ge H.1)]
    refine (hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [(ct.tendsto b).eventually (lt_mem_nhds (show (1-x)/2 < 1-b-x by linarith))]
      with t ht
    change (1-x)/2 < 1-t-x at ht
    unfold val lo
    rw [min_eq_left (le_max_of_le_right ht.le), show 1-x-(1-x)/2 = (1-x)/2 by ring]
    simp
  rcases lt_or_gt_of_ne hr with g|g
  · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h.le,g.le⟩)]
    have xp : 0 < x := by linarith [hx.1]
    have xq : 0 < 1-x := by linarith [hx.2]
    have bp : 0 < b := by linarith
    have sp : 0 < 1-b-x := by linarith
    have H := ((Real.hasDerivAt_log bp.ne').sub
      ((((hasDerivAt_id' b).const_sub 1).sub_const x).log sp.ne')).div_const ((1-x)*x)
    have H' : HasDerivAt (fun t => (Real.log t - Real.log (1-t-x))/((1-x)*x))
        (1/(x*(1-b-x))/b) b := by
      convert H using 1
      field_simp
      ring
    refine H'.congr_of_eventuallyEq ?_
    filter_upwards [(ct.tendsto b).eventually (lt_mem_nhds (show x < 1-b-x by linarith)),
      (ct.tendsto b).eventually (Iio_mem_nhds (show 1-b-x < (1-x)/2 by linarith))] with t ht hu
    change x < 1-t-x at ht
    change 1-t-x < (1-x)/2 at hu
    unfold val lo
    rw [max_eq_right ht.le, min_eq_right hu.le, show 1-x-(1-t-x) = t by ring]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Icc (1-2*b) ((1-b)/2) from fun H => g.not_ge H.2)]
    refine (hasDerivAt_const b (val b x)).congr_of_eventuallyEq ?_
    filter_upwards [(ct.tendsto b).eventually (Iio_mem_nhds (show 1-b-x < x by linarith))]
      with t ht
    change 1-t-x < x at ht
    unfold val lo
    rw [max_eq_left ht.le, max_eq_left (show 1-b-x ≤ x by linarith)]


private theorem eval_dv {b : ℝ} (hb : 1/3 ≤ b) (hb' : b ≤ 41/100) :
    (∫ x in Set.Icc (1/10:ℝ) (1/2), dv b x) =
    -Real.log (1-(3-1/b))/(b*(1-b)) := by
  have bp : 0 < b := by linarith
  have ha : 0 < 1-2*b := by linarith
  have hc : 1-2*b ≤ (1-b)/2 := by linarith
  have sub : Set.Icc (1-2*b) ((1-b)/2) ⊆ Set.Icc (1/10:ℝ) (1/2) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  unfold dv
  rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right sub,
    integral_div, integ ha hc (show (1-b)/2 < 1-b by linarith),
    show 1-b-(1-b)/2 = (1-b)/2 by ring, show 1-b-(1-2*b) = b by ring,
    show 1-(3-1/b) = (1-2*b)/b by field_simp; ring,
    Real.log_div ha.ne' bp.ne', div_mul_eq_div_div]
  ring

theorem volume_deriv {b:ℝ} (hb:1/3 ≤ b) (hb':b ≤ 41/100) :
    HasDerivAt vol (-Real.log (1-(3-1/b))/(b*(1-b))) b := by
  let S := Set.Icc (1/10:ℝ) (1/2)
  let μ := volume.restrict S
  have hm : MeasurableSet S := measurableSet_Icc
  have H : vol = fun t => ∫ x, val t x ∂μ := by
    funext t
    exact setIntegral_congr_fun hm fun _ hx => val_eq t hx
  have hi : ∀ t, Integrable (val t) μ := fun t => (cont t).integrableOn_Icc
  have he : ∀ c : ℝ, ∀ᵐ x ∂μ, x ≠ c := by
    intro c
    rw [ae_iff]
    simp
  have hs : ∀ᵐ x ∂μ, x ∈ S := ae_restrict_mem hm
  rw [H, ← eval_dv hb hb']
  refine (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := val) (F' := dv b) (bound := fun _ => (400:ℝ)) (μ := μ)
    (Filter.univ_mem : Set.univ ∈ 𝓝 b)
    (Eventually.of_forall fun t => (hi t).aestronglyMeasurable) (hi b) ?_ ?_ ?_ ?_).2
  · apply Measurable.aestronglyMeasurable
    unfold dv
    exact Measurable.indicator (by fun_prop) measurableSet_Icc
  · exact hs.mono fun _ hx => lip hx
  · exact integrableOn_const (s := Set.Icc (1/10:ℝ) (1/2)) (μ := volume) isCompact_Icc.measure_lt_top.ne
  · filter_upwards [hs, he (1-2*b), he ((1-b)/2)] with x hx hl hr
    exact diff hb hx hl hr

end CapRow
