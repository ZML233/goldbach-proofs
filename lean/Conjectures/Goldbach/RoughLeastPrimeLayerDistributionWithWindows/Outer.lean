import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Basic

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace Lay

private lemma divO {A B u v c M d r : ℝ} (hc : 0 < c) (hu : c ≤ u) (hv : c ≤ v)
    (hm : |B| ≤ M) (hd : |A-B| ≤ d) (hr : |u-v| ≤ r) :
    |A/u - B/v| ≤ d/c + M*r/(c*c) := by
  have up := hc.trans_le hu
  have vp := hc.trans_le hv
  rw [show A/u - B/v = (A-B)/u + B*(v-u)/(u*v) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos up]
    exact div_le_div₀ (le_trans (abs_nonneg _) hd) hd hc hu
  · rw [abs_div, abs_mul, abs_sub_comm v, abs_of_pos (mul_pos up vp)]
    exact div_le_div₀ (mul_nonneg ((abs_nonneg _).trans hm) ((abs_nonneg _).trans hr))
      (mul_le_mul hm hr (abs_nonneg _) ((abs_nonneg _).trans hm))
      (mul_pos hc hc) (mul_le_mul hu hv hc.le up.le)

private lemma div4O {A B u v K r : ℝ} (hu : 1/4 ≤ u) (hv : 1/4 ≤ v)
    (hm : |B| ≤ 1) (hd : |A-B| ≤ K*r) (hr : |u-v| ≤ r) (hk : 0 ≤ K) (hr' : 0 ≤ r) :
    |A/u - B/v| ≤ 16*((1+K)*r) := by
  apply (divO (by norm_num) hu hv hm hd hr).trans
  norm_num [div_eq_mul_inv]
  nlinarith [mul_nonneg hk hr']

private lemma smallO {A u : ℝ} (hu : 1/4 ≤ u) (hm : |A| ≤ 1) : |A/u| ≤ 4 := by
  rw [abs_div, abs_of_pos (show 0 < u by linarith), div_le_iff₀ (by linarith : 0 < u)]
  linarith

private def clipO (y : ℝ) := min (max y 0) 1
private def funO (η : ℝ) (R : ℝ → ℝ → ℝ) (x y : ℝ) :=
  R x (clipO y) / max (1-x-y) (1/4) / max y η
private def loO (a : ℝ → ℝ) (x : ℝ) := max x (a x)
private def hiO (a b : ℝ → ℝ) (x : ℝ) := max (loO a x) (min ((1-x)/2) (b x))

private lemma clipI (y : ℝ) : clipO y ∈ I :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

variable {η K : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {x u : ℝ}

private lemma contO (he : 0 < η) (hk : 0 ≤ K) (hw : Good K W a b R) (hx : x ∈ I) :
    Continuous (funO η R x) := by
  have h : LipschitzWith ⟨K,hk⟩ (fun y => R x (clipO y)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro y z
    rw [Real.dist_eq, Real.dist_eq]
    apply ((hw x hx).2.2.2.2 _ (clipI y) _ (clipI z)).trans
    apply mul_le_mul_of_nonneg_left _ hk
    exact (abs_min_sub_min_le_max (max y 0) 1 (max z 0) 1).trans
      (max_le (abs_max_sub_max_le_abs y z 0) (by rw [sub_self, abs_zero]; exact abs_nonneg _))
  exact (h.continuous.div (show Continuous (fun y : ℝ => max (1-x-y) (1/4)) by fun_prop)
    (fun y => ne_of_gt ((by norm_num : (0:ℝ)<1/4).trans_le (le_max_right _ _)))).div
    (show Continuous (fun y : ℝ => max y η) by fun_prop)
    (fun y => ne_of_gt (he.trans_le (le_max_right _ _)))

private lemma fun_boundO (he : 0 < η) (hw : Good K W a b R) (hx : x ∈ I) (y : ℝ) :
    |funO η R x y| ≤ 4/η := by
  unfold funO
  rw [abs_div, abs_of_pos (he.trans_le (le_max_right y η))]
  exact div_le_div₀ (by norm_num) (smallO (le_max_right _ _) ((hw x hx).2.2.2.1 _ (clipI y)))
    he (le_max_right _ _)

private lemma fun_diffO (he : 0 < η) (hk : 0 ≤ K) (hw : Good K W a b R)
    (hR : ∀ y ∈ I, lip K (fun x => R x y)) (hx : x ∈ I) (hu : u ∈ I) (y : ℝ) :
    |funO η R x y - funO η R u y| ≤ 16*((1+K)*|x-u|)/η := by
  unfold funO
  rw [← sub_div, abs_div, abs_of_pos (he.trans_le (le_max_right y η))]
  refine div_le_div₀ (by positivity) (div4O (le_max_right _ _) (le_max_right _ _)
    ((hw u hu).2.2.2.1 _ (clipI y)) (hR _ (clipI y) x hx u hu) ?_ hk (abs_nonneg _))
    he (le_max_right _ _)
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rw [show 1-x-y-(1-u-y) = u-x by ring, abs_sub_comm]

private lemma idO (he : 0 < η) (hx : x ∈ Set.Icc η (1/2)) :
    J a b R x = ∫ y in loO a x..hiO a b x, funO η R x y := by
  let z := min ((1-x)/2) (b x)
  change (∫ y in Set.Icc (loO a x) z, R x y / (y*(1-x-y))) =
    ∫ y in loO a x..max (loO a x) z, funO η R x y
  rcases le_or_gt (loO a x) z with hz|hz
  · rw [max_eq_right hz, intervalIntegral.integral_of_le hz, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    have hyx : x ≤ y := (le_max_left _ _).trans hy.1
    have hyt : y ≤ (1-x)/2 := hy.2.trans (min_le_left _ _)
    have hy0 := he.le.trans (hx.1.trans hyx)
    have hy1 : y ≤ 1 := by linarith [hx.1]
    have hv : 1/4 ≤ 1-x-y := by linarith [hx.2]
    rw [funO, clipO, max_eq_left hy0, min_eq_left hy1, max_eq_left hv,
      max_eq_left (hx.1.trans hyx)]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  · rw [Set.Icc_eq_empty_of_lt hz, setIntegral_empty, max_eq_left hz.le,
      intervalIntegral.integral_same]

private lemma lenO (hw : Good K W a b R) (hx : x ∈ I) :
    |hiO a b x - loO a x| ≤ 1 := by
  have hlo : 0 ≤ loO a x := hx.1.trans (le_max_left _ _)
  have hu : loO a x ≤ 1 := max_le hx.2 (hw x hx).2.1.2
  have hh : hiO a b x ≤ 1 :=
    max_le hu ((min_le_right _ _).trans (hw x hx).2.2.1.2)
  rw [abs_of_nonneg (sub_nonneg.mpr (show loO a x ≤ hiO a b x from le_max_left _ _))]
  linarith

private lemma endsO (hk : 0 ≤ K) (ha : lip K a) (hb : lip K b) (hx : x ∈ I) (hu : u ∈ I) :
    |loO a x - loO a u| ≤ (1+K)*|x-u| ∧ |hiO a b x - hiO a b u| ≤ (1+K)*|x-u| := by
  have h1 : |x-u| ≤ (1+K)*|x-u| := by linarith [mul_nonneg hk (abs_nonneg (x-u))]
  have h2 : K*|x-u| ≤ (1+K)*|x-u| := by linarith [abs_nonneg (x-u)]
  have hlo : |loO a x - loO a u| ≤ (1+K)*|x-u| :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 ((ha x hx u hu).trans h2))
  refine ⟨hlo, (abs_max_sub_max_le_max _ _ _ _).trans (max_le hlo
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ((hb x hx u hu).trans h2))))⟩
  rw [show (1-x)/2-(1-u)/2 = (u-x)/2 by ring, abs_div, abs_sub_comm u]
  norm_num
  linarith [abs_nonneg (x-u)]

private lemma intO {g : ℝ → ℝ} {C d l r : ℝ} (hc : 0 ≤ C)
    (hg : ∀ y, |g y| ≤ C) (hl : |r-l| ≤ d) :
    |∫ y in l..r, g y| ≤ C*d := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans
    (mul_le_mul_of_nonneg_left hl hc)
  exact fun y _ => by rw [Real.norm_eq_abs]; exact hg y

private lemma diffO (he : 0 < η) (hk : 0 ≤ K) (hw : Good K W a b R)
    (ha : lip K a) (hb : lip K b) (hR : ∀ y ∈ I, lip K (fun x => R x y))
    (hx : x ∈ Set.Icc η (1/2)) (hu : u ∈ Set.Icc η (1/2)) :
    |J a b R x - J a b R u| ≤ 24*((1+K)*|x-u|)/η := by
  have hxI : x ∈ I := ⟨he.le.trans hx.1, hx.2.trans (by norm_num)⟩
  have huI : u ∈ I := ⟨he.le.trans hu.1, hu.2.trans (by norm_num)⟩
  have cx := contO he hk hw hxI
  have cu := contO he hk hw huI
  obtain ⟨hl,hr⟩ := endsO hk ha hb hxI huI
  have e1 := intO (by positivity) (fun_boundO he hw huI) hl
  have e2 := intO (by positivity) (fun_boundO he hw huI) hr
  have e3 := intO (g := fun y => funO η R x y - funO η R u y)
    (C := 16*((1+K)*|x-u|)/η) (by positivity)
    (fun_diffO he hk hw hR hxI huI) (lenO hw hxI)
  rw [intervalIntegral.integral_sub (cx.intervalIntegrable _ _) (cu.intervalIntegrable _ _)] at e3
  rw [idO he hx, idO he hu]
  have t1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (cu.intervalIntegrable (loO a u) (loO a x)) (cu.intervalIntegrable (loO a x) (hiO a b x))
  have t2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (cu.intervalIntegrable (loO a u) (hiO a b u)) (cu.intervalIntegrable (hiO a b u) (hiO a b x))
  have eq : 24*((1+K)*|x-u|)/η =
      16*((1+K)*|x-u|)/η * 1 + 4/η*((1+K)*|x-u|) + 4/η*((1+K)*|x-u|) := by ring
  rw [eq]
  exact abs_le.mpr ⟨by linarith only [t1,t2,abs_le.mp e1,abs_le.mp e2,abs_le.mp e3],
    by linarith only [t1,t2,abs_le.mp e1,abs_le.mp e2,abs_le.mp e3]⟩

theorem outer_mass {η K : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (he : 0 < η) (he' : η ≤ 1/2) (_hk : 0 ≤ K) (hw : Good K W a b R)
    (_hW : lip K W) (_ha : lip K a) (_hb : lip K b) (_hR : ∀ y ∈ I, lip K (fun x => R x y)) :
    ∀ x ∈ Set.Icc η (1/2), |W x / (1-x)+J a b R x| ≤ 10/η := by
  intro x hx
  have hxI : x ∈ I := ⟨he.le.trans hx.1, hx.2.trans (by norm_num)⟩
  have hw' := smallO (show 1/4 ≤ 1-x by linarith [hx.2]) (hw x hxI).1
  rw [idO he hx]
  have hj := intO (by positivity) (fun_boundO he hw hxI) (lenO hw hxI)
  refine (abs_add_le _ _).trans ((add_le_add hw' hj).trans ?_)
  field_simp
  linarith

theorem outer_lip {η K : ℝ} {W a b : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (he : 0 < η) (he' : η ≤ 1/2) (hk : 0 ≤ K) (hw : Good K W a b R)
    (hW : lip K W) (ha : lip K a) (hb : lip K b) (hR : ∀ y ∈ I, lip K (fun x => R x y)) :
    let f := fun x : ℝ => (W x / (1-x) + J a b R x) / x
    peak η (1/2) f (10 / η^2) ∧ ls η (1/2) f (500*(1+K)/η^3) := by
  have hm := outer_mass he he' hk hw hW ha hb hR
  constructor
  · intro x hx
    change |(W x / (1-x) + J a b R x) / x| ≤ _
    rw [abs_div, abs_of_pos (he.trans_le hx.1)]
    exact (div_le_div₀ (by positivity) (hm x hx) he hx.1).trans (by ring_nf; exact le_rfl)
  intro x hx u hu
  have hxI : x ∈ I := ⟨he.le.trans hx.1, hx.2.trans (by norm_num)⟩
  have huI : u ∈ I := ⟨he.le.trans hu.1, hu.2.trans (by norm_num)⟩
  have hr : |1-x-(1-u)| ≤ |x-u| := by
    rw [show 1-x-(1-u) = u-x by ring, abs_sub_comm]
  have hw' := div4O (show 1/4 ≤ 1-x by linarith [hx.2])
    (show 1/4 ≤ 1-u by linarith [hu.2]) (hw u huI).1 (hW x hxI u huI) hr hk (abs_nonneg _)
  have hj := diffO he hk hw ha hb hR hx hu
  have ht : 0 ≤ (1+K)*|x-u| := by positivity
  have hsum : |W x/(1-x)+J a b R x - (W u/(1-u)+J a b R u)| ≤
      40*((1+K)*|x-u|)/η := by
    rw [add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add hw' hj).trans
    field_simp
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  apply (divO he hx.1 hu.1 (hm u hu) hsum (le_refl |x-u|)).trans
  field_simp
  linarith [mul_le_mul_of_nonneg_right he' ht, mul_nonneg hk (abs_nonneg (x-u)),
    abs_nonneg (x-u)]

end Lay
