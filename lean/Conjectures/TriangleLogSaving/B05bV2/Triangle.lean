import Conjectures.TriangleLogSaving.B05bV2.Density

/-! Reflection of the original iterated integral, including the square at the center. -/

noncomputable section
namespace TLSJoin
open Set Filter Topology MeasureTheory

def triangle (Y : ℝ) :=
  ∫ x in (1:ℝ)..(Y-1), ∫ y in (1:ℝ)..(Y-x), g x*g y

def crossTerm (a x : ℝ) := g x * prim (2*a-x)

theorem crossTerm_int (a b c : ℝ) : IntervalIntegrable (crossTerm a) volume b c :=
  (g_int b c).mul_continuousOn
    (prim_cont.comp (continuous_const.sub continuous_id)).continuousOn

theorem g_right (x : ℝ) : ContinuousWithinAt g (Ioi x) x := by
  rcases lt_or_ge x 2 with hx|hx
  · refine (continuousWithinAt_const (b := -1)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with y hy
      rw [g,f_zero hy,zero_sub]
    · rw [g,f_zero hx,zero_sub]
  rcases lt_or_ge x x₀ with hx'|hx'
  · refine (continuousWithinAt_const (b := 0)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx')] with y hy hy'
      rw [g,f_one (hx.trans (le_of_lt hy)) hy',sub_self]
    · rw [g,f_one hx hx',sub_self]
  · exact (g_cont x hx').mono fun _ hy => hx'.trans (le_of_lt hy)

theorem prim_right (x : ℝ) : HasDerivWithinAt prim (g x) (Ioi x) x := by
  have he : HasDerivWithinAt prim (g x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (g_int 1 x)
      ((f_meas.sub_const 1).stronglyMeasurable.stronglyMeasurableAtFilter) (g_right x)
  exact he.mono Set.Ioi_subset_Ici_self

theorem prim_deriv {x : ℝ} (hx : x₀ < x) : HasDerivAt prim (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (g_int 1 x)
    ((f_meas.sub_const 1).stronglyMeasurable.stronglyMeasurableAtFilter)
    (g_cont.continuousAt (Ici_mem_nhds hx))

theorem cross_reflection {a : ℝ} (ha : x₀ ≤ a) :
    (∫ x in (1:ℝ)..a, crossTerm a (2*a-x)) =
      (∫ x in (1:ℝ)..a, crossTerm a x) - prim a ^ 2 := by
  have ha' : 1 ≤ a := by linarith [x₀_ge]
  have hc : Continuous (fun x => prim (2*a-x)) :=
    prim_cont.comp (continuous_const.sub continuous_id)
  have hd (x : ℝ) (hx : x ∈ Ioo (min 1 a) (max 1 a)) :
      HasDerivWithinAt (fun x => prim (2*a-x)) (-g (2*a-x)) (Ioi x) x := by
    rw [max_eq_right ha'] at hx
    have he := (prim_deriv (by linarith [hx.2] : x₀ < 2*a-x)).comp x
      ((hasDerivAt_id' x).const_sub (2*a))
    rw [mul_neg_one] at he
    exact he.hasDerivWithinAt
  have hi : IntervalIntegrable (fun x => -g (2*a-x)) volume 1 a := by
    have hh := ((g_int (2*a-1) (2*a-a)).comp_sub_left (2*a)).neg
    rwa [sub_sub_cancel,sub_sub_cancel] at hh
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    prim_cont.continuousOn hc.continuousOn (fun x _ => prim_right x) hd (g_int _ _) hi
  have h₁ : prim 1 = 0 := by simp [prim]
  have hr (x : ℝ) : prim x * -g (2*a-x) = -crossTerm a (2*a-x) := by
    rw [crossTerm,sub_sub_cancel,mul_neg,mul_comm]
  simp_rw [hr] at he
  rw [intervalIntegral.integral_neg,show 2*a-a = a by ring,h₁,zero_mul,sub_zero] at he
  unfold crossTerm at *
  linarith

theorem triangle_eq {a : ℝ} (ha : x₀ ≤ a) :
    triangle (2*a) = 2*(∫ x in (1:ℝ)..a, crossTerm a x) - prim a ^ 2 := by
  have hh : triangle (2*a) = ∫ x in (1:ℝ)..(2*a-1), crossTerm a x := by
    unfold triangle
    apply intervalIntegral.integral_congr
    intro x _
    exact intervalIntegral.integral_const_mul (g x) g
  have he := cross_reflection ha
  rw [intervalIntegral.integral_comp_sub_left,show 2*a-a = a by ring] at he
  rw [hh,← intervalIntegral.integral_add_adjacent_intervals (crossTerm_int a 1 a)
    (crossTerm_int a a _),he]
  ring

end TLSJoin
