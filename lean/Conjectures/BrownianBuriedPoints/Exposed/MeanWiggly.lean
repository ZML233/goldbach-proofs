import Conjectures.BrownianBuriedPoints.Exposed.TopoReduce
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Conjectures.BrownianBuriedPoints.ExposedMeanWiggly

noncomputable section

open Set Topology MeasureTheory MeasureTheory.Measure
open Conjectures.BrownianBuriedPoints.ExposedTopoReduce
open scoped ENNReal NNReal Classical

/-! ### Part 1: Perpendicular distance, flatness, and dyadic scale index -/

/-- Perpendicular distance from `w` to the line through `u` and `v` in `ℂ`. -/
def perpDist (u v w : ℂ) : ℝ :=
  |((w - u) * star (v - u)).im| / ‖v - u‖

lemma perpDist_nonneg (u v w : ℂ) : 0 ≤ perpDist u v w :=
  div_nonneg (abs_nonneg _) (norm_nonneg _)

/-- A compact set `K ⊆ ℂ` is `β`-flat if some diametric pair `u, v ∈ K` keeps all points of `K`
within perpendicular distance `< β * diam K` of the line `u v`. -/
def IsFlat (K : Set ℂ) (β : ℝ) : Prop :=
  ∃ u ∈ K, ∃ v ∈ K, dist u v = Metric.diam K ∧ ∀ w ∈ K, perpDist u v w < β * Metric.diam K

/-- Integer dyadic scale index `m` such that `2 ^ (-m) < d ≤ 2 * 2 ^ (-m)`. -/
def scaleIdx (d : ℝ) : ℤ :=
  Int.floor (- Real.log d / Real.log 2) + 1

lemma scaleIdx_bounds {d : ℝ} (hd : 0 < d) :
    (2 : ℝ) ^ (-(scaleIdx d)) < d ∧ d ≤ 2 * (2 : ℝ) ^ (-(scaleIdx d)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m : ℤ := Int.floor (- Real.log d / Real.log 2)
  have hm1 : (m : ℝ) ≤ - Real.log d / Real.log 2 := Int.floor_le _
  have hm2 : - Real.log d / Real.log 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  change (2 : ℝ) ^ (-(m + 1 : ℤ)) < d ∧ d ≤ 2 * (2 : ℝ) ^ (-(m + 1 : ℤ))
  have hzpow : ∀ k : ℤ, (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := fun k => by
    rw [← Real.rpow_intCast (2 : ℝ) k, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hzpow (-(m + 1 : ℤ))]
  have h1 : -(((m : ℝ) + 1) * Real.log 2) < Real.log d := by
    have : - Real.log d < ((m : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hm2
    linarith
  have h2 : Real.log d ≤ -(m : ℝ) * Real.log 2 := by
    have := (le_div_iff₀ hlog2).mp hm1
    linarith
  constructor
  · have := Real.exp_lt_exp.mpr (show (((-(m + 1 : ℤ) : ℤ) : ℝ) * Real.log 2) < Real.log d by
      push_cast; linarith)
    rwa [Real.exp_log hd] at this
  · have hexp : d ≤ Real.exp (-(m : ℝ) * Real.log 2) := by
      rw [← Real.exp_log hd]; exact Real.exp_le_exp.mpr h2
    have h2eq : 2 * Real.exp (((-(m + 1 : ℤ) : ℤ) : ℝ) * Real.log 2) =
        Real.exp (-(m : ℝ) * Real.log 2) := by
      calc 2 * Real.exp (((-(m + 1 : ℤ) : ℤ) : ℝ) * Real.log 2)
          = Real.exp (Real.log 2) * Real.exp (((-(m + 1 : ℤ) : ℤ) : ℝ) * Real.log 2) := by
              rw [Real.exp_log (by norm_num)]
        _ = Real.exp (Real.log 2 + ((-(m + 1 : ℤ) : ℤ) : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
        _ = Real.exp (-(m : ℝ) * Real.log 2) := by congr 1; push_cast; ring
    linarith

lemma scaleIdx_antitone {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (h : d₁ ≤ d₂) :
    scaleIdx d₂ ≤ scaleIdx d₁ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold scaleIdx
  have hle : - Real.log d₂ / Real.log 2 ≤ - Real.log d₁ / Real.log 2 :=
    div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hd₁ h)) hlog2.le
  linarith [Int.floor_mono hle]

lemma scaleIdx_ge_of_le_zpow {d : ℝ} (hd : 0 < d) {k : ℤ} (h : d ≤ (2 : ℝ) ^ (-k)) :
    k ≤ scaleIdx d := by
  have ⟨h1, _⟩ := scaleIdx_bounds hd
  by_contra hlt; push Not at hlt
  have hle : (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(scaleIdx d)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith

lemma scaleIdx_sub_le_of_mul_le {d d' c : ℝ} (hd : 0 < d) (hd' : 0 < d') (hc : 0 < c)
    (h : c * d ≤ d') (N : ℕ) (hN : 1 ≤ c * (2 : ℝ) ^ N) :
    scaleIdx d' - scaleIdx d ≤ (N : ℤ) := by
  have ⟨h1, _⟩ := scaleIdx_bounds hd
  have ⟨_, h2'⟩ := scaleIdx_bounds hd'
  by_contra hgt; push Not at hgt
  have hpow : (2 : ℝ) ^ (-(scaleIdx d')) ≤ (2 : ℝ) ^ (-(scaleIdx d + (N : ℤ) + 1)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsplit : 2 * (2 : ℝ) ^ (-(scaleIdx d + (N : ℤ) + 1)) =
      (2 : ℝ) ^ (-(scaleIdx d)) / (2 : ℝ) ^ N := by
    rw [show -(scaleIdx d + (N : ℤ) + 1) = -(scaleIdx d) - ((N : ℤ) + 1) by ring,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast, zpow_one]
    field_simp
  have hd'_le : d' ≤ (2 : ℝ) ^ (-(scaleIdx d)) / (2 : ℝ) ^ N := by linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hcd : c * (2 : ℝ) ^ (-(scaleIdx d)) < c * d := mul_lt_mul_of_pos_left h1 hc
  have hmul : d' * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (-(scaleIdx d)) := (le_div_iff₀ hpow_pos).mp hd'_le
  have hmul2 : c * d * (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (-(scaleIdx d)) :=
    (mul_le_mul_of_nonneg_right h hpow_pos.le).trans hmul
  have hpos_p : 0 < (2 : ℝ) ^ (-(scaleIdx d)) := by positivity
  have hlt_d : (2 : ℝ) ^ (-(scaleIdx d)) < d * (c * (2 : ℝ) ^ N) := by
    calc (2 : ℝ) ^ (-(scaleIdx d)) < d := h1
      _ = d * 1 := (mul_one d).symm
      _ ≤ d * (c * (2 : ℝ) ^ N) := mul_le_mul_of_nonneg_left hN hd.le
  nlinarith only [hmul2, hlt_d]

lemma scaleIdx_sub_le_one_of_three_quarters_lt {d d' : ℝ} (hd : 0 < d) (h : (3 / 4 : ℝ) * d < d') :
    scaleIdx d' - scaleIdx d ≤ 1 := by
  have hd' : 0 < d' := by linarith
  have ⟨h1, _⟩ := scaleIdx_bounds hd
  have ⟨_, h2'⟩ := scaleIdx_bounds hd'
  by_contra hgt; push Not at hgt
  have hpow : (2 : ℝ) ^ (-(scaleIdx d')) ≤ (2 : ℝ) ^ (-(scaleIdx d + 2)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hsplit : 2 * (2 : ℝ) ^ (-(scaleIdx d + 2)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(scaleIdx d)) := by
    rw [show -(scaleIdx d + 2) = -(scaleIdx d) - 2 by ring,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  have hd'_le : d' ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(scaleIdx d)) := by linarith
  linarith

/-! ### Part 2: Elementary triangle geometry and 2-child / 6-child splitting -/

lemma dist_add_dist_ge_of_perpDist {u v w : ℂ} (huv : u ≠ v) :
    (dist u v) ^ 2 + 4 * (perpDist u v w) ^ 2 ≤ (dist u w + dist v w) ^ 2 := by
  set d : ℝ := ‖v - u‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  set z : ℂ := (w - u) * star (v - u)
  set x : ℝ := z.re / d
  set y : ℝ := d - x
  set h : ℝ := |z.im| / d
  have hduv : dist u v = d := by rw [Complex.dist_eq, norm_sub_rev]
  have ha_sq : (dist u w) ^ 2 = x ^ 2 + h ^ 2 := by
    have hnorm : ‖z‖ ^ 2 = (dist u w) ^ 2 * d ^ 2 := by
      dsimp only [z, d]
      rw [Complex.dist_eq, norm_sub_rev, norm_mul, norm_star, mul_pow]
    have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdiv : (dist u w) ^ 2 = (z.re ^ 2 + z.im ^ 2) / d ^ 2 := by
      rw [← hnsq, hnorm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd.ne')]
    rw [hdiv]; dsimp only [x, h]; rw [div_pow, div_pow, sq_abs, ← add_div]
  have hb_sq : (dist v w) ^ 2 = y ^ 2 + h ^ 2 := by
    have hz' : (w - v) * star (v - u) = z - ((d ^ 2 : ℝ) : ℂ) := by
      dsimp only [z, d]
      have hmul : (v - u) * star (v - u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
        change (v - u) * starRingEnd ℂ (v - u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination -hmul
    have hre' : ((w - v) * star (v - u)).re = z.re - d ^ 2 := by
      rw [hz', Complex.sub_re, Complex.ofReal_re]
    have him' : ((w - v) * star (v - u)).im = z.im := by
      rw [hz', Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hnorm : ‖(w - v) * star (v - u)‖ ^ 2 = (dist v w) ^ 2 * d ^ 2 := by
      dsimp only [d]
      rw [Complex.dist_eq, norm_sub_rev, norm_mul, norm_star, mul_pow]
    have hnsq : ‖(w - v) * star (v - u)‖ ^ 2 = (z.re - d ^ 2) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre', him']; ring
    have hdiv : (dist v w) ^ 2 = ((z.re - d ^ 2) ^ 2 + z.im ^ 2) / d ^ 2 := by
      rw [← hnsq, hnorm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hd.ne')]
    rw [hdiv]; dsimp only [y, x, h]; field_simp [hd.ne']; rw [sq_abs]; ring
  have hab_prod : x * y + h ^ 2 ≤ dist u w * dist v w := by
    have hsq : (x * y + h ^ 2) ^ 2 ≤ (dist u w * dist v w) ^ 2 := by
      rw [mul_pow, ha_sq, hb_sq]
      nlinarith [sq_nonneg (h * (x - y))]
    nlinarith [mul_nonneg (dist_nonneg (x := u) (y := w)) (dist_nonneg (x := v) (y := w))]
  rw [hduv]; change d ^ 2 + 4 * h ^ 2 ≤ (dist u w + dist v w) ^ 2
  have hxy : x + y = d := by dsimp only [y]; ring
  nlinarith [ha_sq, hb_sq, hab_prod, hxy]

lemma perpDist_le_dist_left {u v w : ℂ} (huv : u ≠ v) : perpDist u v w ≤ dist u w := by
  have hd : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  unfold perpDist; rw [div_le_iff₀ hd]
  calc |((w - u) * star (v - u)).im|
      ≤ ‖(w - u) * star (v - u)‖ := Complex.abs_im_le_norm _
    _ = ‖w - u‖ * ‖v - u‖ := by rw [norm_mul, norm_star]
    _ = dist u w * ‖v - u‖ := by rw [Complex.dist_eq, norm_sub_rev]

lemma perpDist_le_dist_right {u v w : ℂ} (huv : u ≠ v) : perpDist u v w ≤ dist v w := by
  have hd : 0 < ‖v - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv.symm)
  have hz' : (w - v) * star (v - u) = (w - u) * star (v - u) - ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : (v - u) * star (v - u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ) := by
      change (v - u) * starRingEnd ℂ (v - u) = ((‖v - u‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination -hmul
  have him : ((w - u) * star (v - u)).im = ((w - v) * star (v - u)).im := by
    rw [hz', Complex.sub_im, Complex.ofReal_im, sub_zero]
  unfold perpDist; rw [him, div_le_iff₀ hd]
  calc |((w - v) * star (v - u)).im|
      ≤ ‖(w - v) * star (v - u)‖ := Complex.abs_im_le_norm _
    _ = ‖w - v‖ * ‖v - u‖ := by rw [norm_mul, norm_star]
    _ = dist v w * ‖v - u‖ := by rw [Complex.dist_eq, norm_sub_rev]

lemma exists_diam_pair {K : Set ℂ} (hK_comp : IsCompact K) (hK_ne : K.Nonempty) :
    ∃ u ∈ K, ∃ v ∈ K, dist u v = Metric.diam K := by
  obtain ⟨z₀, hz₀⟩ := hK_ne
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, hmax⟩ := (hK_comp.prod hK_comp).exists_isMaxOn ⟨(z₀, z₀), hz₀, hz₀⟩
    (continuous_fst.dist continuous_snd).continuousOn
  refine ⟨u, hu, v, hv, le_antisymm (Metric.dist_le_diam_of_mem hK_comp.isBounded hu hv) ?_⟩
  exact Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
    hmax (show (a, b) ∈ K ×ˢ K from ⟨ha, hb⟩)

lemma flat_two_split {K : Set ℂ} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hd : 0 < Metric.diam K) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ (K₁ K₂ : Set ℂ),
      K₁ ⊆ K ∧ K₂ ⊆ K ∧
      IsCompact K₁ ∧ IsConnected K₁ ∧ IsCompact K₂ ∧ IsConnected K₂ ∧
      ((1 - ε) / 2) * Metric.diam K ≤ Metric.diam K₁ ∧
      Metric.diam K₁ ≤ (1 - ε) * Metric.diam K ∧
      ((1 - ε) / 2) * Metric.diam K ≤ Metric.diam K₂ ∧
      Metric.diam K₂ ≤ (1 - ε) * Metric.diam K ∧
      ∀ a ∈ K₁, ∀ b ∈ K₂, ε * Metric.diam K ≤ dist a b := by
  set d := Metric.diam K
  obtain ⟨u, hu, v, hv, huv⟩ := exists_diam_pair hK_comp hK_conn.nonempty
  set r : ℝ := ((1 - ε) / 2) * d
  have h1mε : 0 < 1 - ε := by linarith
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < dist u v := by rw [huv]; dsimp only [r, d]; nlinarith
  have hr_lt' : r < dist v u := by rw [dist_comm]; exact hr_lt
  obtain ⟨h1_sub, h1_comp, h1_conn, hu1, z₁, hz₁, hz₁u⟩ :=
    boundary_bumping_closedBall hK_comp hK_conn hu hv hr_pos hr_lt
  obtain ⟨h2_sub, h2_comp, h2_conn, hv2, z₂, hz₂, hz₂v⟩ :=
    boundary_bumping_closedBall hK_comp hK_conn hv hu hr_pos hr_lt'
  set K₁ := connectedComponentIn (K ∩ Metric.closedBall u r) u
  set K₂ := connectedComponentIn (K ∩ Metric.closedBall v r) v
  refine ⟨K₁, K₂, h1_sub.trans Set.inter_subset_left, h2_sub.trans Set.inter_subset_left,
    h1_comp, h1_conn, h2_comp, h2_conn, ?_, ?_, ?_, ?_, ?_⟩
  · calc r = dist z₁ u := hz₁u.symm
      _ ≤ Metric.diam K₁ := Metric.dist_le_diam_of_mem h1_comp.isBounded hz₁ hu1
  · calc Metric.diam K₁ ≤ Metric.diam (Metric.closedBall u r) :=
          Metric.diam_mono (h1_sub.trans Set.inter_subset_right) Metric.isBounded_closedBall
      _ ≤ 2 * r := Metric.diam_closedBall hr_pos.le
      _ = (1 - ε) * d := by dsimp only [r]; ring
  · calc r = dist z₂ v := hz₂v.symm
      _ ≤ Metric.diam K₂ := Metric.dist_le_diam_of_mem h2_comp.isBounded hz₂ hv2
  · calc Metric.diam K₂ ≤ Metric.diam (Metric.closedBall v r) :=
          Metric.diam_mono (h2_sub.trans Set.inter_subset_right) Metric.isBounded_closedBall
      _ ≤ 2 * r := Metric.diam_closedBall hr_pos.le
      _ = (1 - ε) * d := by dsimp only [r]; ring
  · intro a ha b hb
    have hau : dist a u ≤ r := Metric.mem_closedBall.mp (h1_sub ha).2
    have hbv : dist b v ≤ r := Metric.mem_closedBall.mp (h2_sub hb).2
    have h1 := dist_triangle u a v
    have h2 := dist_triangle a b v
    rw [dist_comm u a, huv] at h1
    dsimp only [r] at hau hbv
    linarith

lemma wiggly_six_split {K : Set ℂ} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hd : 0 < Metric.diam K) {β ε : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16)
    (hε0 : 0 < ε) (hε1 : ε ≤ β ^ 2 / 32) (hnot_flat : ¬ IsFlat K β) :
    ∃ (Kc : Fin 6 → Set ℂ) (rc : Fin 6 → ℝ),
      (∀ c, Kc c ⊆ K ∧ IsCompact (Kc c) ∧ IsConnected (Kc c)) ∧
      (∀ c, (β ^ 2 / 8) * Metric.diam K ≤ rc c ∧
        rc c ≤ Metric.diam (Kc c) ∧
        Metric.diam (Kc c) ≤ 2 * rc c ∧
        2 * rc c ≤ (1 - ε) * Metric.diam K) ∧
      (1 + β ^ 2 / 4) * Metric.diam K ≤ ∑ c : Fin 6, rc c ∧
      (∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → ∀ a ∈ Kc c₁, ∀ b ∈ Kc c₂,
        (ε * β ^ 2 / 4) * Metric.diam K ≤ dist a b) := by
  set d := Metric.diam K
  obtain ⟨u, hu, v, hv, huv⟩ := exists_diam_pair hK_comp hK_conn.nonempty
  have huv_ne : u ≠ v := by intro heq; rw [heq, dist_self] at huv; linarith
  have hex_w : ∃ w ∈ K, β * d ≤ perpDist u v w := by
    by_contra h; push Not at h; exact hnot_flat ⟨u, hu, v, hv, huv, h⟩
  obtain ⟨w, hw, hw_perp⟩ := hex_w
  set a : ℝ := dist u w
  set b : ℝ := dist v w
  have ha_le : a ≤ d := Metric.dist_le_diam_of_mem hK_comp.isBounded hu hw
  have hb_le : b ≤ d := Metric.dist_le_diam_of_mem hK_comp.isBounded hv hw
  have ha_ge : β * d ≤ a := hw_perp.trans (perpDist_le_dist_left huv_ne)
  have hb_ge : β * d ≤ b := hw_perp.trans (perpDist_le_dist_right huv_ne)
  have hab_ge : (1 + β ^ 2) * d ≤ a + b := by
    have hsq := dist_add_dist_ge_of_perpDist huv_ne (w := w)
    rw [huv] at hsq
    have h1 : (β * d) ^ 2 ≤ (perpDist u v w) ^ 2 := pow_le_pow_left₀ (by positivity) hw_perp 2
    have h2 : ((1 + β ^ 2) * d) ^ 2 ≤ d ^ 2 + 4 * (β * d) ^ 2 := by
      have hβle1 : β ^ 2 ≤ 1 := by nlinarith
      have hβsq : β ^ 4 ≤ 2 * β ^ 2 := by nlinarith [sq_nonneg β]
      nlinarith [sq_nonneg d, hβsq]
    have h3 : ((1 + β ^ 2) * d) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
    nlinarith [dist_nonneg (x := u) (y := w), dist_nonneg (x := v) (y := w)]
  set R₁ : ℝ := (d + a - b) / 2
  set R₂ : ℝ := (d + b - a) / 2
  set R₃ : ℝ := (a + b - d) / 2
  have hR₁_ge : (β / 2) * d ≤ R₁ := by dsimp only [R₁]; linarith
  have hR₂_ge : (β / 2) * d ≤ R₂ := by dsimp only [R₂]; linarith
  have hR₃_ge : (β ^ 2 / 2) * d ≤ R₃ := by dsimp only [R₃]; linarith
  have hR₁_ge2 : (β ^ 2 / 2) * d ≤ R₁ := by nlinarith
  have hR₂_ge2 : (β ^ 2 / 2) * d ≤ R₂ := by nlinarith
  have hR₁_lt : (1 - ε) * R₁ < dist u v := by rw [huv]; dsimp only [R₁]; nlinarith
  have hR₂_lt : (1 - ε) * R₂ < dist v u := by rw [dist_comm, huv]; dsimp only [R₂]; nlinarith
  have hR₃_lt : (1 - ε) * R₃ < dist w u := by
    rw [dist_comm]; change (1 - ε) * R₃ < a; dsimp only [R₃]; nlinarith
  have h1mε : 1 / 2 ≤ 1 - ε := by nlinarith
  have hR₁'_pos : 0 < (1 - ε) * R₁ := by nlinarith
  have hR₂'_pos : 0 < (1 - ε) * R₂ := by nlinarith
  have hR₃'_pos : 0 < (1 - ε) * R₃ := by nlinarith
  obtain ⟨h1_sub, h1_comp, h1_conn, hu1, q₁, hq₁, hq₁u⟩ :=
    boundary_bumping_closedBall hK_comp hK_conn hu hv hR₁'_pos hR₁_lt
  obtain ⟨h2_sub, h2_comp, h2_conn, hv2, q₂, hq₂, hq₂v⟩ :=
    boundary_bumping_closedBall hK_comp hK_conn hv hu hR₂'_pos hR₂_lt
  obtain ⟨h3_sub, h3_comp, h3_conn, hw3, q₃, hq₃, hq₃w⟩ :=
    boundary_bumping_closedBall hK_comp hK_conn hw hu hR₃'_pos hR₃_lt
  set M₁ := connectedComponentIn (K ∩ Metric.closedBall u ((1 - ε) * R₁)) u
  set M₂ := connectedComponentIn (K ∩ Metric.closedBall v ((1 - ε) * R₂)) v
  set M₃ := connectedComponentIn (K ∩ Metric.closedBall w ((1 - ε) * R₃)) w
  have hsplit_pair : ∀ (M : Set ℂ) (_hM_comp : IsCompact M) (_hM_conn : IsConnected M)
      (p q : ℂ) (_hp : p ∈ M) (_hq : q ∈ M) (R' : ℝ) (_hR' : 0 < R') (_hpq : dist q p = R'),
      let r := ((1 - ε) / 2) * R'
      ∃ A B : Set ℂ, A ⊆ M ∧ B ⊆ M ∧ IsCompact A ∧ IsConnected A ∧ IsCompact B ∧ IsConnected B ∧
        r ≤ Metric.diam A ∧ Metric.diam A ≤ 2 * r ∧
        r ≤ Metric.diam B ∧ Metric.diam B ≤ 2 * r ∧
        ∀ x ∈ A, ∀ y ∈ B, ε * R' ≤ dist x y := by
    intro M hM_comp hM_conn p q hp hq R' hR' hpq
    set r := ((1 - ε) / 2) * R'
    have hr_pos : 0 < r := by dsimp only [r]; nlinarith only [h1mε, hR']
    have hr_lt1 : r < dist p q := by rw [dist_comm, hpq]; dsimp only [r]; nlinarith only [hε0, hR']
    have hr_lt2 : r < dist q p := by rw [hpq]; dsimp only [r]; nlinarith only [hε0, hR']
    obtain ⟨ha_sub, ha_comp, ha_conn, hpa, za, hza, hzap⟩ :=
      boundary_bumping_closedBall hM_comp hM_conn hp hq hr_pos hr_lt1
    obtain ⟨hb_sub, hb_comp, hb_conn, hqb, zb, hzb, hzbq⟩ :=
      boundary_bumping_closedBall hM_comp hM_conn hq hp hr_pos hr_lt2
    refine ⟨connectedComponentIn (M ∩ Metric.closedBall p r) p,
      connectedComponentIn (M ∩ Metric.closedBall q r) q,
      ha_sub.trans Set.inter_subset_left, hb_sub.trans Set.inter_subset_left,
      ha_comp, ha_conn, hb_comp, hb_conn, ?_, ?_, ?_, ?_, ?_⟩
    · calc r = dist za p := hzap.symm
        _ ≤ Metric.diam _ := Metric.dist_le_diam_of_mem ha_comp.isBounded hza hpa
    · calc Metric.diam _ ≤ Metric.diam (Metric.closedBall p r) :=
            Metric.diam_mono (ha_sub.trans Set.inter_subset_right) Metric.isBounded_closedBall
        _ ≤ 2 * r := Metric.diam_closedBall hr_pos.le
    · calc r = dist zb q := hzbq.symm
        _ ≤ Metric.diam _ := Metric.dist_le_diam_of_mem hb_comp.isBounded hzb hqb
    · calc Metric.diam _ ≤ Metric.diam (Metric.closedBall q r) :=
            Metric.diam_mono (hb_sub.trans Set.inter_subset_right) Metric.isBounded_closedBall
        _ ≤ 2 * r := Metric.diam_closedBall hr_pos.le
    · intro x hx y hy
      have hxp : dist x p ≤ r := Metric.mem_closedBall.mp (ha_sub hx).2
      have hyq : dist y q ≤ r := Metric.mem_closedBall.mp (hb_sub hy).2
      have h1 := dist_triangle p x q
      have h2 := dist_triangle x y q
      rw [dist_comm p x, dist_comm p q, hpq] at h1
      dsimp only [r] at hxp hyq
      linarith only [hxp, hyq, h1, h2]
  obtain ⟨A₁, B₁, hA₁M, hB₁M, hA₁_comp, hA₁_conn, hB₁_comp, hB₁_conn,
    hA₁_lo, hA₁_hi, hB₁_lo, hB₁_hi, hAB₁_sep⟩ :=
    hsplit_pair M₁ h1_comp h1_conn u q₁ hu1 hq₁ ((1 - ε) * R₁) hR₁'_pos hq₁u
  obtain ⟨A₂, B₂, hA₂M, hB₂M, hA₂_comp, hA₂_conn, hB₂_comp, hB₂_conn,
    hA₂_lo, hA₂_hi, hB₂_lo, hB₂_hi, hAB₂_sep⟩ :=
    hsplit_pair M₂ h2_comp h2_conn v q₂ hv2 hq₂ ((1 - ε) * R₂) hR₂'_pos hq₂v
  obtain ⟨A₃, B₃, hA₃M, hB₃M, hA₃_comp, hA₃_conn, hB₃_comp, hB₃_conn,
    hA₃_lo, hA₃_hi, hB₃_lo, hB₃_hi, hAB₃_sep⟩ :=
    hsplit_pair M₃ h3_comp h3_conn w q₃ hw3 hq₃ ((1 - ε) * R₃) hR₃'_pos hq₃w
  have hM12 : ∀ x ∈ M₁, ∀ y ∈ M₂, ε * d ≤ dist x y := by
    intro x hx y hy
    have hxu : dist x u ≤ (1 - ε) * R₁ := Metric.mem_closedBall.mp (h1_sub hx).2
    have hyv : dist y v ≤ (1 - ε) * R₂ := Metric.mem_closedBall.mp (h2_sub hy).2
    have h1 := dist_triangle u x v
    have h2 := dist_triangle x y v
    rw [dist_comm u x, huv] at h1
    change d ≤ dist x u + dist x v at h1
    have hR12' : (1 - ε) * R₁ + (1 - ε) * R₂ = (1 - ε) * d := by
      rw [← mul_add, show R₁ + R₂ = d by dsimp only [R₁, R₂]; ring]
    linarith only [hxu, hyv, h1, h2, hR12']
  have hM13 : ∀ x ∈ M₁, ∀ y ∈ M₃, ε * β * d ≤ dist x y := by
    intro x hx y hy
    have hxu : dist x u ≤ (1 - ε) * R₁ := Metric.mem_closedBall.mp (h1_sub hx).2
    have hyw : dist y w ≤ (1 - ε) * R₃ := Metric.mem_closedBall.mp (h3_sub hy).2
    have h1 := dist_triangle u x w
    have h2 := dist_triangle x y w
    rw [dist_comm u x] at h1
    have hR13 : R₁ + R₃ = a := by dsimp only [R₁, R₃]; ring
    nlinarith only [hxu, hyw, h1, h2, hR13, ha_ge, hε0]
  have hM23 : ∀ x ∈ M₂, ∀ y ∈ M₃, ε * β * d ≤ dist x y := by
    intro x hx y hy
    have hxv : dist x v ≤ (1 - ε) * R₂ := Metric.mem_closedBall.mp (h2_sub hx).2
    have hyw : dist y w ≤ (1 - ε) * R₃ := Metric.mem_closedBall.mp (h3_sub hy).2
    have h1 := dist_triangle v x w
    have h2 := dist_triangle x y w
    rw [dist_comm v x] at h1
    have hR23 : R₂ + R₃ = b := by dsimp only [R₂, R₃]; ring
    nlinarith only [hxv, hyw, h1, h2, hR23, hb_ge, hε0]
  let Kc : Fin 6 → Set ℂ := ![A₁, B₁, A₂, B₂, A₃, B₃]
  let rc : Fin 6 → ℝ :=
    ![((1 - ε) / 2) * ((1 - ε) * R₁), ((1 - ε) / 2) * ((1 - ε) * R₁),
      ((1 - ε) / 2) * ((1 - ε) * R₂), ((1 - ε) / 2) * ((1 - ε) * R₂),
      ((1 - ε) / 2) * ((1 - ε) * R₃), ((1 - ε) / 2) * ((1 - ε) * R₃)]
  have ha_nn : 0 ≤ a := dist_nonneg
  have hb_nn : 0 ≤ b := dist_nonneg
  have hR_le_d : R₁ ≤ d ∧ R₂ ≤ d ∧ R₃ ≤ d := by
    dsimp only [R₁, R₂, R₃]
    exact ⟨by linarith only [ha_le, hb_nn], by linarith only [hb_le, ha_nn], by linarith only [ha_le, hb_le, hd]⟩
  have hβ_le1 : β ≤ 1 := by linarith only [hβ1]
  have hβ2_le1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ_le1]
  have hε_le14 : ε ≤ 1 / 4 := by nlinarith only [hε1, hβ2_le1]
  have h1mε_sq : 1 / 2 ≤ (1 - ε) ^ 2 := by nlinarith only [hε0, hε_le14]
  have hεβ_le : (ε * β ^ 2 / 4) * d ≤ ε * β * d := by
    have : β ^ 2 / 4 ≤ β := by nlinarith only [hβ0, hβ_le1]
    have : 0 ≤ ε * d := mul_nonneg hε0.le hd.le
    nlinarith only [this, ‹β ^ 2 / 4 ≤ β›]
  have hεd_le : (ε * β ^ 2 / 4) * d ≤ ε * d := by
    have : β ^ 2 / 4 ≤ 1 := by linarith only [hβ2_le1]
    have : 0 ≤ ε * d := mul_nonneg hε0.le hd.le
    nlinarith only [this, ‹β ^ 2 / 4 ≤ 1›]
  have hεR₁ : (ε * β ^ 2 / 4) * d ≤ ε * ((1 - ε) * R₁) := by
    have h1 : (β ^ 2 / 4) * d ≤ (1 - ε) * R₁ := by
      have : 0 ≤ R₁ := by nlinarith only [hR₁_ge2, hd, sq_nonneg β]
      nlinarith only [h1mε, hR₁_ge2, this]
    nlinarith only [h1, hε0]
  have hεR₂ : (ε * β ^ 2 / 4) * d ≤ ε * ((1 - ε) * R₂) := by
    have h1 : (β ^ 2 / 4) * d ≤ (1 - ε) * R₂ := by
      have : 0 ≤ R₂ := by nlinarith only [hR₂_ge2, hd, sq_nonneg β]
      nlinarith only [h1mε, hR₂_ge2, this]
    nlinarith only [h1, hε0]
  have hεR₃ : (ε * β ^ 2 / 4) * d ≤ ε * ((1 - ε) * R₃) := by
    have h1 : (β ^ 2 / 4) * d ≤ (1 - ε) * R₃ := by
      have : 0 ≤ R₃ := by nlinarith only [hR₃_ge, hd, sq_nonneg β]
      nlinarith only [h1mε, hR₃_ge, this]
    nlinarith only [h1, hε0]
  have hR_bound : ∀ R : ℝ, (β ^ 2 / 2) * d ≤ R → R ≤ d →
      (β ^ 2 / 8) * d ≤ ((1 - ε) / 2) * ((1 - ε) * R) ∧
      2 * (((1 - ε) / 2) * ((1 - ε) * R)) ≤ (1 - ε) * d := by
    intro R hlo hhi
    have hRnn : 0 ≤ R := by nlinarith only [hlo, hd, sq_nonneg β]
    have h1mε_nn : 0 ≤ 1 - ε := by linarith only [h1mε]
    have h1mε_le1 : 1 - ε ≤ 1 := by linarith only [hε0]
    constructor
    · have h1 : ((1 - ε) / 2) * ((1 - ε) * R) = ((1 - ε) ^ 2 / 2) * R := by ring
      rw [h1]
      have h2 : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 / 2 := by linarith only [h1mε_sq]
      calc (β ^ 2 / 8) * d = (1 / 4) * ((β ^ 2 / 2) * d) := by ring
        _ ≤ (1 / 4) * R := mul_le_mul_of_nonneg_left hlo (by norm_num)
        _ ≤ ((1 - ε) ^ 2 / 2) * R := mul_le_mul_of_nonneg_right h2 hRnn
    · have h1 : 2 * (((1 - ε) / 2) * ((1 - ε) * R)) = (1 - ε) * ((1 - ε) * R) := by ring
      rw [h1]
      have h2 : (1 - ε) * R ≤ d := by nlinarith only [h1mε_le1, hhi, hRnn]
      exact mul_le_mul_of_nonneg_left h2 h1mε_nn
  refine ⟨Kc, rc, ?_, ?_, ?_, ?_⟩
  · intro c; fin_cases c
    · exact ⟨hA₁M.trans (h1_sub.trans Set.inter_subset_left), hA₁_comp, hA₁_conn⟩
    · exact ⟨hB₁M.trans (h1_sub.trans Set.inter_subset_left), hB₁_comp, hB₁_conn⟩
    · exact ⟨hA₂M.trans (h2_sub.trans Set.inter_subset_left), hA₂_comp, hA₂_conn⟩
    · exact ⟨hB₂M.trans (h2_sub.trans Set.inter_subset_left), hB₂_comp, hB₂_conn⟩
    · exact ⟨hA₃M.trans (h3_sub.trans Set.inter_subset_left), hA₃_comp, hA₃_conn⟩
    · exact ⟨hB₃M.trans (h3_sub.trans Set.inter_subset_left), hB₃_comp, hB₃_conn⟩
  · intro c; fin_cases c
    · exact ⟨(hR_bound R₁ hR₁_ge2 hR_le_d.1).1, hA₁_lo, hA₁_hi, (hR_bound R₁ hR₁_ge2 hR_le_d.1).2⟩
    · exact ⟨(hR_bound R₁ hR₁_ge2 hR_le_d.1).1, hB₁_lo, hB₁_hi, (hR_bound R₁ hR₁_ge2 hR_le_d.1).2⟩
    · exact ⟨(hR_bound R₂ hR₂_ge2 hR_le_d.2.1).1, hA₂_lo, hA₂_hi, (hR_bound R₂ hR₂_ge2 hR_le_d.2.1).2⟩
    · exact ⟨(hR_bound R₂ hR₂_ge2 hR_le_d.2.1).1, hB₂_lo, hB₂_hi, (hR_bound R₂ hR₂_ge2 hR_le_d.2.1).2⟩
    · exact ⟨(hR_bound R₃ hR₃_ge hR_le_d.2.2).1, hA₃_lo, hA₃_hi, (hR_bound R₃ hR₃_ge hR_le_d.2.2).2⟩
    · exact ⟨(hR_bound R₃ hR₃_ge hR_le_d.2.2).1, hB₃_lo, hB₃_hi, (hR_bound R₃ hR₃_ge hR_le_d.2.2).2⟩
  · simp only [Fin.sum_univ_six, rc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsumR : R₁ + R₂ + R₃ = (d + a + b) / 2 := by dsimp only [R₁, R₂, R₃]; ring
    have hsumR_ge : (1 + β ^ 2 / 2) * d ≤ R₁ + R₂ + R₃ := by linarith only [hsumR, hab_ge]
    have hlhs : ((1 - ε) / 2) * ((1 - ε) * R₁) + ((1 - ε) / 2) * ((1 - ε) * R₁) +
        (((1 - ε) / 2) * ((1 - ε) * R₂) + ((1 - ε) / 2) * ((1 - ε) * R₂) +
        (((1 - ε) / 2) * ((1 - ε) * R₃) + ((1 - ε) / 2) * ((1 - ε) * R₃))) =
        (1 - ε) ^ 2 * (R₁ + R₂ + R₃) := by ring
    have hsq1 : (1 - 2 * ε) ≤ (1 - ε) ^ 2 := by nlinarith only [sq_nonneg ε]
    have hprod : (1 + β ^ 2 / 4) ≤ (1 - 2 * ε) * (1 + β ^ 2 / 2) := by
      have hβle1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
      have : 2 * ε * (1 + β ^ 2 / 2) ≤ β ^ 2 / 4 := by nlinarith only [hε0, hε1, hβle1, sq_nonneg β]
      linarith only [this]
    have hposR : 0 ≤ R₁ + R₂ + R₃ := by nlinarith only [hsumR_ge, hd, sq_nonneg β]
    have h1m2 : 0 ≤ 1 - 2 * ε := by nlinarith only [hε1, hβ0, hβ1]
    nlinarith only [hlhs, hsq1, hsumR_ge, hprod, hposR, h1m2, hd]
  · intro c₁ c₂ hne x hx y hy
    have hsep_pair : ∀ (i j : Fin 6), i < j → ∀ a ∈ Kc i, ∀ b ∈ Kc j,
        (ε * β ^ 2 / 4) * d ≤ dist a b := by
      intro i j hij a ha b hb
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      change i < j at hij
      interval_cases i <;> interval_cases j
      · exact hεR₁.trans (hAB₁_sep a ha b hb)
      · exact hεd_le.trans (hM12 a (hA₁M ha) b (hA₂M hb))
      · exact hεd_le.trans (hM12 a (hA₁M ha) b (hB₂M hb))
      · exact hεβ_le.trans (hM13 a (hA₁M ha) b (hA₃M hb))
      · exact hεβ_le.trans (hM13 a (hA₁M ha) b (hB₃M hb))
      · exact hεd_le.trans (hM12 a (hB₁M ha) b (hA₂M hb))
      · exact hεd_le.trans (hM12 a (hB₁M ha) b (hB₂M hb))
      · exact hεβ_le.trans (hM13 a (hB₁M ha) b (hA₃M hb))
      · exact hεβ_le.trans (hM13 a (hB₁M ha) b (hB₃M hb))
      · exact hεR₂.trans (hAB₂_sep a ha b hb)
      · exact hεβ_le.trans (hM23 a (hA₂M ha) b (hA₃M hb))
      · exact hεβ_le.trans (hM23 a (hA₂M ha) b (hB₃M hb))
      · exact hεβ_le.trans (hM23 a (hB₂M ha) b (hA₃M hb))
      · exact hεβ_le.trans (hM23 a (hB₂M ha) b (hB₃M hb))
      · exact hεR₃.trans (hAB₃_sep a ha b hb)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hsep_pair c₁ c₂ hlt x hx y hy
    · rw [dist_comm]; exact hsep_pair c₂ c₁ hgt y hy x hx

/-! ### Part 3: Elementary 2D ball packing without Lebesgue measure -/

lemma card_separated_in_closedBall {ι : Type*} (S : Finset ι) (z : ι → ℂ) (x₀ : ℂ)
    {R δ : ℝ} (_hR : 0 ≤ R) (hδ : 0 < δ)
    (hin : ∀ i ∈ S, dist (z i) x₀ ≤ R)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → δ ≤ dist (z i) (z j)) :
    S.card ≤ (2 * (Nat.ceil (2 * R / δ) + 1) + 1) ^ 2 := by
  set M : ℕ := Nat.ceil (2 * R / δ) + 1
  let cell : ι → ℤ × ℤ := fun i =>
    (Int.floor (((z i).re - x₀.re) / (δ / 2)), Int.floor (((z i).im - x₀.im) / (δ / 2)))
  set box : Finset (ℤ × ℤ) := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hmaps : Set.MapsTo cell (S : Set ι) (box : Set (ℤ × ℤ)) := by
    intro i hi
    have hd : ‖z i - x₀‖ ≤ R := by simpa [Complex.dist_eq] using hin i hi
    have hre : |(z i).re - x₀.re| ≤ R := by
      have := (Complex.abs_re_le_norm (z i - x₀)).trans hd
      simpa [Complex.sub_re] using this
    have him : |(z i).im - x₀.im| ≤ R := by
      have := (Complex.abs_im_le_norm (z i - x₀)).trans hd
      simpa [Complex.sub_im] using this
    have hM : 2 * R / δ ≤ (Nat.ceil (2 * R / δ) : ℝ) := Nat.le_ceil _
    have hbd : ∀ t : ℝ, |t| ≤ R → -(M : ℤ) ≤ Int.floor (t / (δ / 2)) ∧
        Int.floor (t / (δ / 2)) ≤ (M : ℤ) := by
      intro t ht
      have hdiv : |t / (δ / 2)| ≤ 2 * R / δ := by
        rw [abs_div, abs_of_pos (half_pos hδ), div_div_eq_mul_div, mul_comm]
        exact div_le_div_of_nonneg_right (by linarith) hδ.le
      have h1 : -(Nat.ceil (2 * R / δ) : ℝ) ≤ t / (δ / 2) := by
        have := (abs_le.mp (hdiv.trans hM)).1; linarith
      have h2 : t / (δ / 2) ≤ (Nat.ceil (2 * R / δ) : ℝ) := (abs_le.mp (hdiv.trans hM)).2
      constructor
      · have hlt : -((M : ℤ) : ℝ) < (Int.floor (t / (δ / 2)) : ℝ) + 1 := by
          have := Int.lt_floor_add_one (t / (δ / 2))
          push_cast [M]; linarith
        have : -(M : ℤ) < Int.floor (t / (δ / 2)) + 1 := by exact_mod_cast hlt
        omega
      · have hle : (Int.floor (t / (δ / 2)) : ℝ) ≤ ((M : ℤ) : ℝ) := by
          have := Int.floor_le (t / (δ / 2))
          push_cast [M]; linarith
        exact_mod_cast hle
    simp only [Finset.mem_coe, box, Finset.mem_product, Finset.mem_Icc, cell]
    exact ⟨hbd _ hre, hbd _ him⟩
  have hinj : Set.InjOn cell (S : Set ι) := by
    intro i hi j hj heq
    by_contra hne
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only [cell] at h1 h2
    have hclose : ∀ a b : ℝ, Int.floor (a / (δ / 2)) = Int.floor (b / (δ / 2)) →
        |a - b| < δ / 2 := by
      intro a b hf
      have ha1 := Int.floor_le (a / (δ / 2))
      have ha2 := Int.lt_floor_add_one (a / (δ / 2))
      have hb1 := Int.floor_le (b / (δ / 2))
      have hb2 := Int.lt_floor_add_one (b / (δ / 2))
      rw [hf] at ha1 ha2
      have hsub : |(a - b) / (δ / 2)| < 1 := by
        rw [sub_div, abs_lt]; constructor <;> linarith
      rw [abs_div, abs_of_pos (half_pos hδ), div_lt_one (half_pos hδ)] at hsub
      exact hsub
    have hre : |((z i) - (z j)).re| < δ / 2 := by
      have := hclose ((z i).re - x₀.re) ((z j).re - x₀.re) h1
      simpa [Complex.sub_re] using this
    have him : |((z i) - (z j)).im| < δ / 2 := by
      have := hclose ((z i).im - x₀.im) ((z j).im - x₀.im) h2
      simpa [Complex.sub_im] using this
    have hnorm : ‖z i - z j‖ ≤ |((z i) - (z j)).re| + |((z i) - (z j)).im| := by
      have hsq : ‖z i - z j‖ ^ 2 ≤ (|((z i) - (z j)).re| + |((z i) - (z j)).im|) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        nlinarith [sq_abs (z i - z j).re, sq_abs (z i - z j).im,
          abs_nonneg (z i - z j).re, abs_nonneg (z i - z j).im]
      nlinarith [norm_nonneg (z i - z j), abs_nonneg (z i - z j).re, abs_nonneg (z i - z j).im]
    have hdist := hsep i hi j hj hne
    rw [Complex.dist_eq] at hdist
    linarith
  calc S.card ≤ box.card := Finset.card_le_card_of_injOn cell hmaps hinj
    _ = (Finset.Icc (-(M : ℤ)) (M : ℤ)).card * (Finset.Icc (-(M : ℤ)) (M : ℤ)).card :=
        Finset.card_product _ _
    _ = (2 * M + 1) ^ 2 := by
        rw [Int.card_Icc, sq]
        congr 1 <;> omega

/-! ### Part 4: Explicit dimension gain parameters -/

def wigglyJump (β : ℝ) : ℕ :=
  Nat.ceil (Real.log (16 / β ^ 2) / Real.log 2) + 2

def wigglyEps (β : ℝ) : ℝ :=
  β ^ 2 / (2048 * (wigglyJump β : ℝ))

def wigglyGain (β : ℝ) : ℝ :=
  β ^ 2 / (2048 * (wigglyJump β : ℝ) * (Real.log (8 / β ^ 2) + 2))

lemma wigglyJump_ge_two (β : ℝ) : 2 ≤ wigglyJump β := by
  unfold wigglyJump; omega

lemma wigglyJump_pow_ge {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β ≤ 1 / 16) :
    1 ≤ (β ^ 2 / 8) * (2 : ℝ) ^ (wigglyJump β) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 16 / β ^ 2 := by positivity
  have hceil : Real.log (16 / β ^ 2) / Real.log 2 ≤ (wigglyJump β : ℝ) := by
    unfold wigglyJump; push_cast
    linarith [Nat.le_ceil (Real.log (16 / β ^ 2) / Real.log 2)]
  have hmul : Real.log (16 / β ^ 2) ≤ (wigglyJump β : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp hceil
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hpos] at hexp
  have hpow : Real.exp ((wigglyJump β : ℝ) * Real.log 2) = (2 : ℝ) ^ (wigglyJump β) := by
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hge : 16 / β ^ 2 ≤ (2 : ℝ) ^ (wigglyJump β) := by linarith
  have hge2 : 16 ≤ β ^ 2 * (2 : ℝ) ^ (wigglyJump β) := by
    have := (div_le_iff₀ (sq_pos_of_pos hβ0)).mp hge
    linarith
  linarith

lemma wigglyEps_pos {β : ℝ} (hβ0 : 0 < β) : 0 < wigglyEps β := by
  unfold wigglyEps
  have hJ : (2 : ℝ) ≤ (wigglyJump β : ℝ) := by exact_mod_cast wigglyJump_ge_two β
  positivity

lemma wigglyEps_le {β : ℝ} (_hβ0 : 0 < β) : wigglyEps β ≤ β ^ 2 / 4096 := by
  unfold wigglyEps
  have hJ : (2 : ℝ) ≤ (wigglyJump β : ℝ) := by exact_mod_cast wigglyJump_ge_two β
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg β]

lemma wigglyGain_pos {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16) : 0 < wigglyGain β := by
  unfold wigglyGain
  have hJ : (2 : ℝ) ≤ (wigglyJump β : ℝ) := by exact_mod_cast wigglyJump_ge_two β
  have hlog : 0 ≤ Real.log (8 / β ^ 2) := Real.log_nonneg (by
    rw [one_le_div (by positivity)]; nlinarith)
  positivity

lemma wigglyGain_le_eps {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16) :
    wigglyGain β ≤ wigglyEps β := by
  unfold wigglyGain wigglyEps
  have hJ : (2 : ℝ) ≤ (wigglyJump β : ℝ) := by exact_mod_cast wigglyJump_ge_two β
  have hlog : 0 ≤ Real.log (8 / β ^ 2) := Real.log_nonneg (by
    rw [one_le_div (by positivity)]; nlinarith)
  exact div_le_div_of_nonneg_left (sq_nonneg β) (by positivity) (by nlinarith)

lemma wiggly_rpow_sum_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16)
    {lamc : Fin 6 → ℝ} (hlo : ∀ c, β ^ 2 / 8 ≤ lamc c)
    (hsum : 1 + β ^ 2 / 4 ≤ ∑ c : Fin 6, lamc c) :
    1 + β ^ 2 / 8 ≤ ∑ c : Fin 6, (lamc c) ^ (1 + wigglyGain β) := by
  set g := wigglyGain β
  have hg_pos : 0 < g := wigglyGain_pos hβ0 hβ1
  have hlog : 0 ≤ Real.log (8 / β ^ 2) := Real.log_nonneg (by
    rw [one_le_div (by positivity)]; nlinarith)
  have hpow_ge : 1 - β ^ 2 / 2048 ≤ (β ^ 2 / 8) ^ g := by
    have hpos : 0 < β ^ 2 / 8 := by positivity
    rw [Real.rpow_def_of_pos hpos]
    have hlog_eq : Real.log (β ^ 2 / 8) = - Real.log (8 / β ^ 2) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_eq]
    have h1 := Real.add_one_le_exp (- (g * Real.log (8 / β ^ 2)))
    have h2 : g * Real.log (8 / β ^ 2) ≤ β ^ 2 / 2048 := by
      have hJ : (2 : ℝ) ≤ (wigglyJump β : ℝ) := by exact_mod_cast wigglyJump_ge_two β
      dsimp only [g, wigglyGain]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hL : Real.log (8 / β ^ 2) ≤ (wigglyJump β : ℝ) * (Real.log (8 / β ^ 2) + 2) := by
        nlinarith only [hJ, hlog]
      nlinarith only [hL, sq_nonneg β]
    rw [neg_mul, mul_comm (Real.log (8 / β ^ 2)) g]
    linarith only [h1, h2]
  have hterm : ∀ c : Fin 6, (1 - β ^ 2 / 2048) * lamc c ≤ (lamc c) ^ (1 + g) := fun c => by
    have hc_pos : 0 < lamc c := lt_of_lt_of_le (by positivity) (hlo c)
    rw [Real.rpow_add hc_pos, Real.rpow_one, mul_comm]
    have hmono : (β ^ 2 / 8) ^ g ≤ (lamc c) ^ g :=
      Real.rpow_le_rpow (by positivity) (hlo c) hg_pos.le
    exact mul_le_mul_of_nonneg_left (hpow_ge.trans hmono) hc_pos.le
  have hβle1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
  calc 1 + β ^ 2 / 8
      ≤ (1 - β ^ 2 / 2048) * (1 + β ^ 2 / 4) := by nlinarith only [sq_nonneg β, hβle1]
    _ ≤ (1 - β ^ 2 / 2048) * ∑ c : Fin 6, lamc c :=
        mul_le_mul_of_nonneg_left hsum (by nlinarith)
    _ = ∑ c : Fin 6, (1 - β ^ 2 / 2048) * lamc c := Finset.mul_sum _ _ _
    _ ≤ ∑ c : Fin 6, (lamc c) ^ (1 + g) := Finset.sum_le_sum fun c _ => hterm c

/-! ### Part 5: Recursive splitting tree on `List SplitLeaf` -/

structure SplitLeaf where
  K : Set ℂ
  w : ℝ
  hK_comp : IsCompact K
  hK_conn : IsConnected K
  hd_pos : 0 < Metric.diam K
  hw_pos : 0 < w
  nfCount : ℤ → ℕ
  gdCount : ℕ
  wCount : ℕ

/-- Pairwise separation relation between two leaves. -/
def LeavesSep (β : ℝ) (a b : SplitLeaf) : Prop :=
  ∀ x ∈ a.K, ∀ y ∈ b.K,
    (wigglyEps β * β ^ 2 / 4) * max (Metric.diam a.K) (Metric.diam b.K) ≤ dist x y

lemma leavesSep_symm {β : ℝ} {a b : SplitLeaf} (h : LeavesSep β a b) : LeavesSep β b a := by
  intro y hy x hx
  rw [dist_comm, max_comm]
  exact h x hx y hy

/-- Leaf invariant relative to root `(K₀, w₀)`. -/
def LeafGood (β : ℝ) (FlatPred : ℂ → ℤ → Prop) (stop : Set ℂ → Prop)
    (K₀ : Set ℂ) (w₀ : ℝ) (lf : SplitLeaf) : Prop :=
  let ε := wigglyEps β
  let g := wigglyGain β
  let Lβ := wigglyJump β
  let d₀ := Metric.diam K₀
  let s₀ := scaleIdx d₀
  let dl := Metric.diam lf.K
  let sl := scaleIdx dl
  lf.K ⊆ K₀ ∧
  stop lf.K ∧
  ((stop K₀ ∧ lf.K = K₀) ∨
    ∃ P : Set ℂ, lf.K ⊆ P ∧ P ⊆ K₀ ∧ ¬ stop P ∧ (β ^ 2 / 8) * Metric.diam P ≤ dl) ∧
  (∀ s : ℤ, lf.nfCount s ≤ 3) ∧
  (∀ s : ℤ, 0 < lf.nfCount s → s₀ ≤ s ∧ s ≤ sl ∧ ∀ x ∈ lf.K, FlatPred x s) ∧
  (0 < lf.nfCount s₀ → (2 : ℝ) ^ (-s₀) < (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1) * d₀) ∧
  (sl - s₀ ≤ 2 * (((Finset.Icc s₀ sl).sum lf.nfCount : ℕ) : ℤ) +
    (lf.gdCount : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ)) ∧
  (Real.log (lf.w / dl ^ (1 + g)) - Real.log (w₀ / d₀ ^ (1 + g)) ≤
    (g + 4 * ε) * (((Finset.Icc s₀ sl).sum lf.nfCount : ℕ) : ℝ) -
    (β ^ 2 / 16) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ)))

/-- Flat-step leaf lifting transformation. -/
private def liftFlat (d₀ : ℝ) (s₀ : ℤ) (Kc : Set ℂ) (lf : SplitLeaf) : SplitLeaf :=
  if Metric.diam Kc ≤ (3 / 4 : ℝ) * d₀ then
    { lf with nfCount := fun s => lf.nfCount s + (if s = s₀ then 1 else 0) }
  else
    { lf with gdCount := lf.gdCount + 1 }

private lemma liftFlat_K (d₀ : ℝ) (s₀ : ℤ) (Kc : Set ℂ) (lf : SplitLeaf) :
    (liftFlat d₀ s₀ Kc lf).K = lf.K := by
  dsimp only [liftFlat]; split_ifs <;> rfl

private lemma liftFlat_w (d₀ : ℝ) (s₀ : ℤ) (Kc : Set ℂ) (lf : SplitLeaf) :
    (liftFlat d₀ s₀ Kc lf).w = lf.w := by
  dsimp only [liftFlat]; split_ifs <;> rfl

private lemma liftFlat_good {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16)
    (FlatPred : ℂ → ℤ → Prop) (C_root : Set ℂ)
    (hFlat_imp : ∀ (K : Set ℂ), K ⊆ C_root → IsCompact K → IsConnected K →
      0 < Metric.diam K → IsFlat K β →
      ∀ x ∈ K, FlatPred x (scaleIdx (Metric.diam K)))
    (stop : Set ℂ → Prop) {K₀ Kc : Set ℂ} {w₀ : ℝ}
    (hK₀_C : K₀ ⊆ C_root) (hK₀_comp : IsCompact K₀) (hK₀_conn : IsConnected K₀)
    (hK₀_pos : 0 < Metric.diam K₀) (hw₀ : 0 < w₀) (hst : ¬ stop K₀) (hflat : IsFlat K₀ β)
    (hKc_sub : Kc ⊆ K₀) (hKc_pos : 0 < Metric.diam Kc)
    (hKc_lo : ((1 - wigglyEps β) / 2) * Metric.diam K₀ ≤ Metric.diam Kc)
    (hKc_hi : Metric.diam Kc ≤ (1 - wigglyEps β) * Metric.diam K₀)
    (lf : SplitLeaf) (hlf : LeafGood β FlatPred stop Kc (w₀ / 2) lf) :
    LeafGood β FlatPred stop K₀ w₀ (liftFlat (Metric.diam K₀) (scaleIdx (Metric.diam K₀)) Kc lf) := by
  set ε := wigglyEps β
  set g := wigglyGain β
  set Lβ := wigglyJump β
  set d₀ := Metric.diam K₀
  set s₀ := scaleIdx d₀
  have hε_pos : 0 < ε := wigglyEps_pos hβ0
  have hε_le : ε ≤ β ^ 2 / 4096 := wigglyEps_le hβ0
  have hε_le14 : ε ≤ 1 / 4 := hε_le.trans (by nlinarith [sq_nonneg β])
  have hg_pos : 0 < g := wigglyGain_pos hβ0 hβ1
  have hg_le_ε : g ≤ ε := wigglyGain_le_eps hβ0 hβ1
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hlog_1mε : - Real.log (1 - ε) ≤ 2 * ε := by
    have hinv := Real.one_sub_inv_le_log_of_pos h1mε_pos
    have h2 : ε / (1 - ε) ≤ 2 * ε := by rw [div_le_iff₀ h1mε_pos]; nlinarith
    have h3 : 1 - (1 - ε)⁻¹ = - (ε / (1 - ε)) := by field_simp [h1mε_pos.ne']; ring
    linarith
  have hlog_nf : Real.log (2 ^ g / (1 - ε) ^ (1 + g)) ≤ g + 4 * ε := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2),
      Real.log_rpow h1mε_pos]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith [hlog_1mε, hg_pos, hg_le_ε]
  have hlog_gd : Real.log ((1 / 2 : ℝ) / (3 / 4 : ℝ) ^ (1 + g)) ≤ -(β ^ 2 / 16) := by
    have hpow : (3 / 4 : ℝ) ^ (2 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 + g) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hdiv : (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ (1 + g) ≤ 8 / 9 := by
      have h9 : (3 / 4 : ℝ) ^ (2 : ℝ) = 9 / 16 := by norm_num
      rw [div_le_iff₀ (by positivity)]; linarith
    have hlog89 : Real.log (8 / 9 : ℝ) ≤ -1 / 9 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8 / 9); linarith
    exact ((Real.log_le_log (by positivity) hdiv).trans hlog89).trans (by nlinarith)
  rcases hlf with ⟨hlf_sub, hlf_st, hlf_par, hlf_nf3, hlf_supp, hlf_34, hlf_scale, hlf_log⟩
  set dc := Metric.diam Kc
  set sc := scaleIdx dc
  set dl := Metric.diam lf.K
  set sl := scaleIdx dl
  have hdc_le_d₀ : dc ≤ d₀ := hKc_hi.trans (by nlinarith)
  have hdl_le_dc : dl ≤ dc := Metric.diam_mono hlf_sub (hK₀_comp.isBounded.subset hKc_sub)
  have hs₀_le_sc : s₀ ≤ sc := scaleIdx_antitone hKc_pos hdc_le_d₀
  have hsc_le_sl : sc ≤ sl := scaleIdx_antitone lf.hd_pos hdl_le_dc
  have hs₀_le_sl : s₀ ≤ sl := hs₀_le_sc.trans hsc_le_sl
  have hpar' : (stop K₀ ∧ lf.K = K₀) ∨
      ∃ P : Set ℂ, lf.K ⊆ P ∧ P ⊆ K₀ ∧ ¬ stop P ∧ (β ^ 2 / 8) * Metric.diam P ≤ dl := by
    right
    rcases hlf_par with ⟨_, heq⟩ | ⟨P, hP1, hP2, hP3, hP4⟩
    · refine ⟨K₀, hlf_sub.trans hKc_sub, subset_rfl, hst, ?_⟩
      have : dl = dc := congrArg Metric.diam heq
      rw [this]
      have hβle : β ^ 2 / 8 ≤ (1 - ε) / 2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right hβle hK₀_pos.le).trans hKc_lo
    · exact ⟨P, hP1, hP2.trans hKc_sub, hP3, hP4⟩
  have hsum_mono : (Finset.Icc sc sl).sum lf.nfCount = (Finset.Icc s₀ sl).sum lf.nfCount := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left hs₀_le_sc) fun s hs hnot => ?_
    by_contra hne
    have hge := (hlf_supp s (Nat.pos_of_ne_zero hne)).1
    simp only [Finset.mem_Icc] at hs hnot; omega
  by_cases h34 : dc ≤ (3 / 4 : ℝ) * d₀
  · have heq : liftFlat d₀ s₀ Kc lf =
        { lf with nfCount := fun s => lf.nfCount s + (if s = s₀ then 1 else 0) } := by
      dsimp only [liftFlat]; rw [ite_eq_left h34]
    rw [heq]
    have hsc_sub : sc - s₀ ≤ 2 :=
      scaleIdx_sub_le_of_mul_le hK₀_pos hKc_pos (by positivity : (0 : ℝ) < (1 - ε) / 2)
        hKc_lo 2 (by norm_num; linarith)
    have hsum_add : (Finset.Icc s₀ sl).sum (fun s => lf.nfCount s + (if s = s₀ then 1 else 0)) =
        (Finset.Icc sc sl).sum lf.nfCount + 1 := by
      rw [Finset.sum_add_distrib, ← hsum_mono]
      have hs₀_mem : s₀ ∈ Finset.Icc s₀ sl := Finset.mem_Icc.mpr ⟨le_rfl, hs₀_le_sl⟩
      rw [Finset.sum_ite_eq' _ s₀ (fun _ => (1 : ℕ)), ite_eq_left hs₀_mem]
    have h34_new : (2 : ℝ) ^ (-s₀) < (3 / 4 : ℝ) ^ (lf.nfCount s₀) * d₀ := by
      by_cases hpos : 0 < lf.nfCount s₀
      · have hsc_eq : sc = s₀ := le_antisymm (hlf_supp s₀ hpos).1 hs₀_le_sc
        have hprev : (2 : ℝ) ^ (-s₀) < (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1) * dc := by
          rw [← hsc_eq]; exact hlf_34 (hsc_eq.symm ▸ hpos)
        calc (2 : ℝ) ^ (-s₀)
            < (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1) * dc := hprev
          _ ≤ (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1) * ((3 / 4 : ℝ) * d₀) :=
              mul_le_mul_of_nonneg_left h34 (by positivity)
          _ = (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1 + 1) * d₀ := by rw [pow_succ]; ring
          _ = (3 / 4 : ℝ) ^ (lf.nfCount s₀) * d₀ := by rw [Nat.sub_add_cancel hpos]
      · have hz : lf.nfCount s₀ = 0 := Nat.eq_zero_of_not_pos hpos
        rw [hz, pow_zero, one_mul]
        exact (scaleIdx_bounds hK₀_pos).1
    have hnf_le3_s₀ : lf.nfCount s₀ + 1 ≤ 3 := by
      by_contra hgt; push Not at hgt
      have hge3 : 3 ≤ lf.nfCount s₀ := by omega
      have hpow_le : (3 / 4 : ℝ) ^ (lf.nfCount s₀) ≤ (3 / 4 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hge3
      have hd₀_hi := (scaleIdx_bounds hK₀_pos).2
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-s₀) := by positivity
      have h27 : (3 / 4 : ℝ) ^ 3 * 2 < 1 := by norm_num
      have hmul1 : (3 / 4 : ℝ) ^ (lf.nfCount s₀) * d₀ ≤ (3 / 4 : ℝ) ^ 3 * (2 * (2 : ℝ) ^ (-s₀)) :=
        mul_le_mul hpow_le hd₀_hi hK₀_pos.le (by positivity)
      nlinarith only [h34_new, hmul1, h27, hpos2]
    dsimp only [LeafGood]
    refine ⟨hlf_sub.trans hKc_sub, hlf_st, hpar', ?_, ?_, ?_, ?_, ?_⟩
    · intro s; split_ifs with hs
      · subst hs; exact hnf_le3_s₀
      · rw [add_zero]; exact hlf_nf3 s
    · intro s hs_pos
      split_ifs at hs_pos with hs
      · subst hs
        exact ⟨le_rfl, hs₀_le_sl, fun x hx =>
          hFlat_imp K₀ hK₀_C hK₀_comp hK₀_conn hK₀_pos hflat x (hKc_sub (hlf_sub hx))⟩
      · rw [add_zero] at hs_pos
        have h := hlf_supp s hs_pos
        exact ⟨hs₀_le_sc.trans h.1, h.2.1, h.2.2⟩
    · intro _
      change (2 : ℝ) ^ (-s₀) < (3 / 4 : ℝ) ^ ((lf.nfCount s₀ + if s₀ = s₀ then 1 else 0) - 1) * d₀
      simp only [ite_true, Nat.add_sub_cancel]
      exact h34_new
    · change sl - s₀ ≤ 2 * ((((Finset.Icc s₀ sl).sum
        (fun s => lf.nfCount s + if s = s₀ then 1 else 0) : ℕ) : ℤ)) +
        (lf.gdCount : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ)
      rw [hsum_add, Nat.cast_add, Nat.cast_one]
      have hsc_sl : sl - sc ≤ 2 * (((Finset.Icc sc sl).sum lf.nfCount : ℕ) : ℤ) +
          (lf.gdCount : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ) := hlf_scale
      linarith only [hsc_sl, hsc_sub]
    · change Real.log (lf.w / dl ^ (1 + g)) - Real.log (w₀ / d₀ ^ (1 + g)) ≤
        (g + 4 * ε) * ((((Finset.Icc s₀ sl).sum
        (fun s => lf.nfCount s + if s = s₀ then 1 else 0) : ℕ) : ℝ)) -
        (β ^ 2 / 16) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ))
      rw [hsum_add, Nat.cast_add, Nat.cast_one]
      have hstep_log : Real.log ((w₀ / 2) / dc ^ (1 + g)) - Real.log (w₀ / d₀ ^ (1 + g)) ≤ g + 4 * ε := by
        have hratio : ((w₀ / 2) / dc ^ (1 + g)) / (w₀ / d₀ ^ (1 + g)) =
            (1 / 2) * (d₀ / dc) ^ (1 + g) := by
          rw [Real.div_rpow hK₀_pos.le hKc_pos.le]
          field_simp [hw₀.ne', (Real.rpow_pos_of_pos hKc_pos _).ne',
            (Real.rpow_pos_of_pos hK₀_pos _).ne']
        have hdiv_le : d₀ / dc ≤ 2 / (1 - ε) := by
          rw [div_le_div_iff₀ hKc_pos h1mε_pos]; linarith only [hKc_lo]
        have hr_le : (1 / 2 : ℝ) * (d₀ / dc) ^ (1 + g) ≤ 2 ^ g / (1 - ε) ^ (1 + g) := by
          have hp := Real.rpow_le_rpow (div_nonneg hK₀_pos.le hKc_pos.le) hdiv_le
            (show (0 : ℝ) ≤ 1 + g by linarith only [hg_pos])
          rw [Real.div_rpow (by norm_num) h1mε_pos.le,
            Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hp
          calc (1 / 2 : ℝ) * (d₀ / dc) ^ (1 + g)
              ≤ (1 / 2 : ℝ) * (2 * 2 ^ g / (1 - ε) ^ (1 + g)) :=
                mul_le_mul_of_nonneg_left hp (by norm_num)
            _ = 2 ^ g / (1 - ε) ^ (1 + g) := by ring
        have hdiv_pos1 : 0 < (w₀ / 2) / dc ^ (1 + g) :=
          div_pos (half_pos hw₀) (Real.rpow_pos_of_pos hKc_pos _)
        have hdiv_pos2 : 0 < w₀ / d₀ ^ (1 + g) :=
          div_pos hw₀ (Real.rpow_pos_of_pos hK₀_pos _)
        have hr_pos : 0 < (1 / 2 : ℝ) * (d₀ / dc) ^ (1 + g) :=
          mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hK₀_pos hKc_pos) _)
        rw [← Real.log_div hdiv_pos1.ne' hdiv_pos2.ne', hratio]
        exact (Real.log_le_log hr_pos hr_le).trans hlog_nf
      have hlf_log' : Real.log (lf.w / dl ^ (1 + g)) - Real.log ((w₀ / 2) / dc ^ (1 + g)) ≤
          (g + 4 * ε) * (((Finset.Icc sc sl).sum lf.nfCount : ℕ) : ℝ) -
          (β ^ 2 / 16) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ)) := hlf_log
      linarith only [hlf_log', hstep_log]
  · push Not at h34
    have heq : liftFlat d₀ s₀ Kc lf = { lf with gdCount := lf.gdCount + 1 } := by
      dsimp only [liftFlat]; rw [ite_eq_right (not_le.mpr h34)]
    rw [heq]
    have hsc_sub : sc - s₀ ≤ 1 := scaleIdx_sub_le_one_of_three_quarters_lt hK₀_pos h34
    dsimp only [LeafGood]
    refine ⟨hlf_sub.trans hKc_sub, hlf_st, hpar', hlf_nf3,
      fun s hs => let h := hlf_supp s hs; ⟨hs₀_le_sc.trans h.1, h.2.1, h.2.2⟩,
      fun hpos => ?_, ?_, ?_⟩
    · have hsc_eq : sc = s₀ := le_antisymm (hlf_supp s₀ hpos).1 hs₀_le_sc
      have hprev : (2 : ℝ) ^ (-s₀) < (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1) * dc := by
        rw [← hsc_eq]; exact hlf_34 (hsc_eq.symm ▸ hpos)
      exact lt_of_lt_of_le hprev (mul_le_mul_of_nonneg_left hdc_le_d₀ (by positivity))
    · change sl - s₀ ≤ 2 * (((Finset.Icc s₀ sl).sum lf.nfCount : ℕ) : ℤ) +
        ((lf.gdCount + 1 : ℕ) : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ)
      rw [← hsum_mono, Nat.cast_add, Nat.cast_one]
      have hsc_sl : sl - sc ≤ 2 * (((Finset.Icc sc sl).sum lf.nfCount : ℕ) : ℤ) +
          (lf.gdCount : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ) := hlf_scale
      linarith only [hsc_sl, hsc_sub]
    · change Real.log (lf.w / dl ^ (1 + g)) - Real.log (w₀ / d₀ ^ (1 + g)) ≤
        (g + 4 * ε) * (((Finset.Icc s₀ sl).sum lf.nfCount : ℕ) : ℝ) -
        (β ^ 2 / 16) * (((lf.gdCount + 1 : ℕ) : ℝ) + (lf.wCount : ℝ))
      rw [← hsum_mono, Nat.cast_add, Nat.cast_one]
      have hstep_log : Real.log ((w₀ / 2) / dc ^ (1 + g)) - Real.log (w₀ / d₀ ^ (1 + g)) ≤
          -(β ^ 2 / 16) := by
        have hratio : ((w₀ / 2) / dc ^ (1 + g)) / (w₀ / d₀ ^ (1 + g)) =
            (1 / 2) / (dc / d₀) ^ (1 + g) := by
          rw [Real.div_rpow hKc_pos.le hK₀_pos.le]
          field_simp [hw₀.ne', (Real.rpow_pos_of_pos hKc_pos _).ne',
            (Real.rpow_pos_of_pos hK₀_pos _).ne']
        have h34_div : (3 / 4 : ℝ) ≤ dc / d₀ := (le_div_iff₀ hK₀_pos).mpr h34.le
        have hr_le : (1 / 2 : ℝ) / (dc / d₀) ^ (1 + g) ≤ (1 / 2 : ℝ) / (3 / 4 : ℝ) ^ (1 + g) :=
          div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_le_rpow (by norm_num) h34_div (by linarith only [hg_pos]))
        have hdiv_pos1 : 0 < (w₀ / 2) / dc ^ (1 + g) :=
          div_pos (half_pos hw₀) (Real.rpow_pos_of_pos hKc_pos _)
        have hdiv_pos2 : 0 < w₀ / d₀ ^ (1 + g) :=
          div_pos hw₀ (Real.rpow_pos_of_pos hK₀_pos _)
        have hr_pos : 0 < (1 / 2 : ℝ) / (dc / d₀) ^ (1 + g) :=
          div_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos hKc_pos hK₀_pos) _)
        rw [← Real.log_div hdiv_pos1.ne' hdiv_pos2.ne', hratio]
        exact (Real.log_le_log hr_pos hr_le).trans hlog_gd
      have hlf_log' : Real.log (lf.w / dl ^ (1 + g)) - Real.log ((w₀ / 2) / dc ^ (1 + g)) ≤
          (g + 4 * ε) * (((Finset.Icc sc sl).sum lf.nfCount : ℕ) : ℝ) -
          (β ^ 2 / 16) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ)) := hlf_log
      linarith only [hlf_log', hstep_log]

/-- Wiggly-step leaf lifting lemma. -/
private lemma liftWig_good {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16)
    (FlatPred : ℂ → ℤ → Prop) (stop : Set ℂ → Prop)
    {K₀ Kc : Set ℂ} {w₀ rc Z : ℝ}
    (hK₀_comp : IsCompact K₀) (hK₀_pos : 0 < Metric.diam K₀) (hw₀ : 0 < w₀) (hst : ¬ stop K₀)
    (hKc_sub : Kc ⊆ K₀) (hKc_pos : 0 < Metric.diam Kc)
    (hrc_lo : (β ^ 2 / 8) * Metric.diam K₀ ≤ rc)
    (hrc_le_dc : rc ≤ Metric.diam Kc)
    (hKc_hi : Metric.diam Kc ≤ (1 - wigglyEps β) * Metric.diam K₀)
    (hZ_ge : 1 + β ^ 2 / 8 ≤ Z)
    (lf : SplitLeaf)
    (hlf : LeafGood β FlatPred stop Kc (((rc / Metric.diam K₀) ^ (1 + wigglyGain β) / Z) * w₀) lf) :
    LeafGood β FlatPred stop K₀ w₀ { lf with wCount := lf.wCount + 1 } := by
  set ε := wigglyEps β
  set g := wigglyGain β
  set Lβ := wigglyJump β
  set d₀ := Metric.diam K₀
  set s₀ := scaleIdx d₀
  have hε_pos : 0 < ε := wigglyEps_pos hβ0
  have hg_pos : 0 < g := wigglyGain_pos hβ0 hβ1
  have hZ_pos : 0 < Z := by nlinarith only [hZ_ge, sq_nonneg β]
  have hrc_pos : 0 < rc := lt_of_lt_of_le (mul_pos (div_pos (sq_pos_of_pos hβ0) (by norm_num)) hK₀_pos) hrc_lo
  have hwc_pos : 0 < ((rc / d₀) ^ (1 + g) / Z) * w₀ :=
    mul_pos (div_pos (Real.rpow_pos_of_pos (div_pos hrc_pos hK₀_pos) _) hZ_pos) hw₀
  have hlog_wig : Real.log (1 / (1 + β ^ 2 / 8)) ≤ -(β ^ 2 / 16) := by
    rw [one_div, Real.log_inv]
    have hpos : (0 : ℝ) < 1 + β ^ 2 / 8 := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    have h2 : β ^ 2 / 16 ≤ 1 - (1 + β ^ 2 / 8)⁻¹ := by
      have hsub : 1 - (1 + β ^ 2 / 8)⁻¹ = (β ^ 2 / 8) / (1 + β ^ 2 / 8) := by
        field_simp [hpos.ne']; ring
      rw [hsub, le_div_iff₀ hpos]
      have hβle1 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
      nlinarith only [sq_nonneg β, hβle1]
    linarith only [h1, h2]
  rcases hlf with ⟨hlf_sub, hlf_st, hlf_par, hlf_nf3, hlf_supp, hlf_34, hlf_scale, hlf_log⟩
  set dc := Metric.diam Kc
  set sc := scaleIdx dc
  set dl := Metric.diam lf.K
  set sl := scaleIdx dl
  have hdc_le_d₀ : dc ≤ d₀ := hKc_hi.trans (by nlinarith only [hε_pos, hK₀_pos])
  have hdl_le_dc : dl ≤ dc := Metric.diam_mono hlf_sub (hK₀_comp.isBounded.subset hKc_sub)
  have hs₀_le_sc : s₀ ≤ sc := scaleIdx_antitone hKc_pos hdc_le_d₀
  have hsum_mono : (Finset.Icc sc sl).sum lf.nfCount = (Finset.Icc s₀ sl).sum lf.nfCount := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_left hs₀_le_sc) fun s hs hnot => ?_
    by_contra hne
    have hge := (hlf_supp s (Nat.pos_of_ne_zero hne)).1
    simp only [Finset.mem_Icc] at hs hnot; omega
  have hsc_sub : sc - s₀ ≤ (Lβ : ℤ) :=
    scaleIdx_sub_le_of_mul_le hK₀_pos hKc_pos (div_pos (sq_pos_of_pos hβ0) (by norm_num))
      (hrc_lo.trans hrc_le_dc) Lβ (wigglyJump_pow_ge hβ0 hβ1)
  have hpar' : (stop K₀ ∧ lf.K = K₀) ∨
      ∃ P : Set ℂ, lf.K ⊆ P ∧ P ⊆ K₀ ∧ ¬ stop P ∧ (β ^ 2 / 8) * Metric.diam P ≤ dl := by
    right
    rcases hlf_par with ⟨_, heq⟩ | ⟨P, hP1, hP2, hP3, hP4⟩
    · refine ⟨K₀, hlf_sub.trans hKc_sub, subset_rfl, hst, ?_⟩
      have : dl = dc := congrArg Metric.diam heq
      rw [this]
      exact hrc_lo.trans hrc_le_dc
    · exact ⟨P, hP1, hP2.trans hKc_sub, hP3, hP4⟩
  dsimp only [LeafGood]
  refine ⟨hlf_sub.trans hKc_sub, hlf_st, hpar', hlf_nf3,
    fun s hs => let h := hlf_supp s hs; ⟨hs₀_le_sc.trans h.1, h.2.1, h.2.2⟩,
    fun hpos => ?_, ?_, ?_⟩
  · have hsc_eq : sc = s₀ := le_antisymm (hlf_supp s₀ hpos).1 hs₀_le_sc
    have hprev : (2 : ℝ) ^ (-s₀) < (3 / 4 : ℝ) ^ (lf.nfCount s₀ - 1) * dc := by
      rw [← hsc_eq]; exact hlf_34 (hsc_eq.symm ▸ hpos)
    exact lt_of_lt_of_le hprev (mul_le_mul_of_nonneg_left hdc_le_d₀ (by positivity))
  · change sl - s₀ ≤ 2 * (((Finset.Icc s₀ sl).sum lf.nfCount : ℕ) : ℤ) +
      (lf.gdCount : ℤ) + (Lβ : ℤ) * ((lf.wCount + 1 : ℕ) : ℤ)
    rw [← hsum_mono, Nat.cast_add, Nat.cast_one]
    have hsc_sl : sl - sc ≤ 2 * (((Finset.Icc sc sl).sum lf.nfCount : ℕ) : ℤ) +
        (lf.gdCount : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ) := hlf_scale
    linarith only [hsc_sl, hsc_sub]
  · change Real.log (lf.w / dl ^ (1 + g)) - Real.log (w₀ / d₀ ^ (1 + g)) ≤
      (g + 4 * ε) * (((Finset.Icc s₀ sl).sum lf.nfCount : ℕ) : ℝ) -
      (β ^ 2 / 16) * ((lf.gdCount : ℝ) + ((lf.wCount + 1 : ℕ) : ℝ))
    rw [← hsum_mono, Nat.cast_add, Nat.cast_one]
    have hstep_log : Real.log ((((rc / d₀) ^ (1 + g) / Z) * w₀) / dc ^ (1 + g)) -
        Real.log (w₀ / d₀ ^ (1 + g)) ≤ -(β ^ 2 / 16) := by
      have hratio : ((((rc / d₀) ^ (1 + g) / Z) * w₀) / dc ^ (1 + g)) / (w₀ / d₀ ^ (1 + g)) =
          (1 / Z) * (rc / dc) ^ (1 + g) := by
        rw [Real.div_rpow hrc_pos.le hK₀_pos.le, Real.div_rpow hrc_pos.le hKc_pos.le]
        field_simp [hw₀.ne', hZ_pos.ne', (Real.rpow_pos_of_pos hKc_pos _).ne',
          (Real.rpow_pos_of_pos hK₀_pos _).ne']
      have hrc_le_1 : rc / dc ≤ 1 := (div_le_one hKc_pos).mpr hrc_le_dc
      have hrpow_le1 : (rc / dc) ^ (1 + g) ≤ 1 :=
        Real.rpow_le_one (div_nonneg hrc_pos.le hKc_pos.le) hrc_le_1 (by linarith only [hg_pos])
      have hr_le : (1 / Z) * (rc / dc) ^ (1 + g) ≤ 1 / (1 + β ^ 2 / 8) := by
        calc (1 / Z) * (rc / dc) ^ (1 + g)
            ≤ (1 / Z) * 1 := mul_le_mul_of_nonneg_left hrpow_le1 (div_nonneg zero_le_one hZ_pos.le)
          _ = 1 / Z := mul_one _
          _ ≤ 1 / (1 + β ^ 2 / 8) := div_le_div_of_nonneg_left zero_le_one
              (by nlinarith only [sq_nonneg β]) hZ_ge
      have hdiv_pos1 : 0 < (((rc / d₀) ^ (1 + g) / Z) * w₀) / dc ^ (1 + g) :=
        div_pos hwc_pos (Real.rpow_pos_of_pos hKc_pos _)
      have hdiv_pos2 : 0 < w₀ / d₀ ^ (1 + g) :=
        div_pos hw₀ (Real.rpow_pos_of_pos hK₀_pos _)
      have hr_pos : 0 < (1 / Z) * (rc / dc) ^ (1 + g) :=
        mul_pos (div_pos zero_lt_one hZ_pos) (Real.rpow_pos_of_pos (div_pos hrc_pos hKc_pos) _)
      rw [← Real.log_div hdiv_pos1.ne' hdiv_pos2.ne', hratio]
      exact (Real.log_le_log hr_pos hr_le).trans hlog_wig
    have hlf_log' : Real.log (lf.w / dl ^ (1 + g)) -
        Real.log ((((rc / d₀) ^ (1 + g) / Z) * w₀) / dc ^ (1 + g)) ≤
        (g + 4 * ε) * (((Finset.Icc sc sl).sum lf.nfCount : ℕ) : ℝ) -
        (β ^ 2 / 16) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ)) := hlf_log
    linarith only [hlf_log', hstep_log]

private lemma recursive_split_tree {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16)
    (FlatPred : ℂ → ℤ → Prop) (C_root : Set ℂ)
    (hFlat_imp : ∀ (K : Set ℂ), K ⊆ C_root → IsCompact K → IsConnected K →
      0 < Metric.diam K → IsFlat K β →
      ∀ x ∈ K, FlatPred x (scaleIdx (Metric.diam K)))
    (stop : Set ℂ → Prop) {δ_min : ℝ} (hδ_min : 0 < δ_min)
    (hstop_small : ∀ K : Set ℂ, Metric.diam K ≤ δ_min → stop K)
    {K₀ : Set ℂ} (hK₀_C : K₀ ⊆ C_root) (hK₀_comp : IsCompact K₀) (hK₀_conn : IsConnected K₀)
    (hK₀_pos : 0 < Metric.diam K₀) (w₀ : ℝ) (hw₀ : 0 < w₀) :
    ∃ L : List SplitLeaf,
      (L.map SplitLeaf.w).sum = w₀ ∧
      L.Pairwise (LeavesSep β) ∧
      ∀ lf ∈ L, LeafGood β FlatPred stop K₀ w₀ lf := by
  set ε := wigglyEps β
  set g := wigglyGain β
  have hε_pos : 0 < ε := wigglyEps_pos hβ0
  have hε_le : ε ≤ β ^ 2 / 4096 := wigglyEps_le hβ0
  have hε_le32 : ε ≤ β ^ 2 / 32 := hε_le.trans (by nlinarith [sq_nonneg β])
  have hε_le14 : ε ≤ 1 / 4 := hε_le.trans (by nlinarith [sq_nonneg β])
  have hg_pos : 0 < g := wigglyGain_pos hβ0 hβ1
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_lt1 : 1 - ε < 1 := by linarith
  suffices hfuel : ∀ (N : ℕ) (K₀ : Set ℂ) (_hK₀_C : K₀ ⊆ C_root) (hK₀_comp : IsCompact K₀)
      (hK₀_conn : IsConnected K₀) (hK₀_pos : 0 < Metric.diam K₀) (w₀ : ℝ) (hw₀ : 0 < w₀),
      Metric.diam K₀ * (1 - ε) ^ N ≤ δ_min →
      ∃ L : List SplitLeaf,
        (L.map SplitLeaf.w).sum = w₀ ∧
        L.Pairwise (LeavesSep β) ∧
        ∀ lf ∈ L, LeafGood β FlatPred stop K₀ w₀ lf by
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one h1mε_pos.le h1mε_lt1
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (div_pos hδ_min hK₀_pos))).exists
    exact hfuel N K₀ hK₀_C hK₀_comp hK₀_conn hK₀_pos w₀ hw₀ (by
      have := (lt_div_iff₀' hK₀_pos).mp hN; linarith)
  intro N
  induction N with
  | zero =>
    intro K₀ _hK₀_C hK₀_comp hK₀_conn hK₀_pos w₀ hw₀ hle
    rw [pow_zero, mul_one] at hle
    have hst : stop K₀ := hstop_small K₀ hle
    let lf : SplitLeaf := ⟨K₀, w₀, hK₀_comp, hK₀_conn, hK₀_pos, hw₀, fun _ => 0, 0, 0⟩
    refine ⟨[lf], by simp [lf], List.pairwise_singleton _ _, fun x hx => ?_⟩
    rw [List.mem_singleton.mp hx]
    refine ⟨subset_rfl, hst, Or.inl ⟨hst, rfl⟩, fun _ => Nat.zero_le 3,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim,
      by simp [lf], by simp [lf]⟩
  | succ N ih =>
    intro K₀ hK₀_C hK₀_comp hK₀_conn hK₀_pos w₀ hw₀ hle
    by_cases hst : stop K₀
    · let lf : SplitLeaf := ⟨K₀, w₀, hK₀_comp, hK₀_conn, hK₀_pos, hw₀, fun _ => 0, 0, 0⟩
      refine ⟨[lf], by simp [lf], List.pairwise_singleton _ _, fun x hx => ?_⟩
      rw [List.mem_singleton.mp hx]
      refine ⟨subset_rfl, hst, Or.inl ⟨hst, rfl⟩, fun _ => Nat.zero_le 3,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim,
        by simp [lf], by simp [lf]⟩
    · set d₀ := Metric.diam K₀
      set s₀ := scaleIdx d₀
      have hchild_fuel : ∀ K' : Set ℂ, Metric.diam K' ≤ (1 - ε) * d₀ →
          Metric.diam K' * (1 - ε) ^ N ≤ δ_min := fun K' hK' => by
        calc Metric.diam K' * (1 - ε) ^ N
            ≤ (1 - ε) * d₀ * (1 - ε) ^ N :=
              mul_le_mul_of_nonneg_right hK' (pow_nonneg h1mε_pos.le N)
          _ = d₀ * (1 - ε) ^ (N + 1) := by rw [pow_succ]; ring
          _ ≤ δ_min := hle
      by_cases hflat : IsFlat K₀ β
      · -- FLAT 2-CHILD BRANCH
        obtain ⟨K₁, K₂, hK₁_sub, hK₂_sub, hK₁_comp, hK₁_conn, hK₂_comp, hK₂_conn,
          hK₁_lo, hK₁_hi, hK₂_lo, hK₂_hi, hK12_sep⟩ :=
          flat_two_split hK₀_comp hK₀_conn hK₀_pos hε_pos hε_le14
        have hK₁_pos : 0 < Metric.diam K₁ := lt_of_lt_of_le (by positivity) hK₁_lo
        have hK₂_pos : 0 < Metric.diam K₂ := lt_of_lt_of_le (by positivity) hK₂_lo
        have hw_half : 0 < w₀ / 2 := half_pos hw₀
        obtain ⟨L₁, h1_sum, h1_sep, h1_good⟩ :=
          ih K₁ (hK₁_sub.trans hK₀_C) hK₁_comp hK₁_conn hK₁_pos (w₀ / 2) hw_half (hchild_fuel K₁ hK₁_hi)
        obtain ⟨L₂, h2_sum, h2_sep, h2_good⟩ :=
          ih K₂ (hK₂_sub.trans hK₀_C) hK₂_comp hK₂_conn hK₂_pos (w₀ / 2) hw_half (hchild_fuel K₂ hK₂_hi)
        refine ⟨L₁.map (liftFlat d₀ s₀ K₁) ++ L₂.map (liftFlat d₀ s₀ K₂), ?_, ?_, ?_⟩
        · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
          have hm1 : SplitLeaf.w ∘ liftFlat d₀ s₀ K₁ = SplitLeaf.w := funext (liftFlat_w d₀ s₀ K₁)
          have hm2 : SplitLeaf.w ∘ liftFlat d₀ s₀ K₂ = SplitLeaf.w := funext (liftFlat_w d₀ s₀ K₂)
          rw [hm1, hm2, h1_sum, h2_sum]; ring
        · rw [List.pairwise_append]
          refine ⟨(List.pairwise_map.mpr (h1_sep.imp fun h => by
              intro x hx y hy; rw [liftFlat_K] at hx ⊢; rw [liftFlat_K] at hy ⊢; exact h x hx y hy)),
            (List.pairwise_map.mpr (h2_sep.imp fun h => by
              intro x hx y hy; rw [liftFlat_K] at hx ⊢; rw [liftFlat_K] at hy ⊢; exact h x hx y hy)),
            fun a ha b hb => ?_⟩
          obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          intro x hx y hy
          rw [liftFlat_K] at hx ⊢
          rw [liftFlat_K] at hy ⊢
          have ha_sub : a₀.K ⊆ K₁ := (h1_good a₀ ha₀).1
          have hb_sub : b₀.K ⊆ K₂ := (h2_good b₀ hb₀).1
          have hda : Metric.diam a₀.K ≤ d₀ :=
            Metric.diam_mono (ha_sub.trans hK₁_sub) hK₀_comp.isBounded
          have hdb : Metric.diam b₀.K ≤ d₀ :=
            Metric.diam_mono (hb_sub.trans hK₂_sub) hK₀_comp.isBounded
          have hmax : max (Metric.diam a₀.K) (Metric.diam b₀.K) ≤ d₀ := max_le hda hdb
          have hβ2 : β ^ 2 ≤ 1 := by nlinarith only [hβ0, hβ1]
          have hεβ : ε * β ^ 2 / 4 ≤ ε := by nlinarith only [hε_pos, hβ2]
          calc (ε * β ^ 2 / 4) * max (Metric.diam a₀.K) (Metric.diam b₀.K)
              ≤ ε * d₀ := mul_le_mul hεβ hmax (le_max_of_le_left a₀.hd_pos.le) hε_pos.le
            _ ≤ dist x y := hK12_sep x (ha_sub hx) y (hb_sub hy)
        · intro lf hlf
          rcases List.mem_append.mp hlf with h1 | h2
          · obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp h1
            exact liftFlat_good hβ0 hβ1 FlatPred C_root hFlat_imp stop hK₀_C hK₀_comp hK₀_conn
              hK₀_pos hw₀ hst hflat hK₁_sub hK₁_pos hK₁_lo hK₁_hi a₀ (h1_good a₀ ha₀)
          · obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp h2
            exact liftFlat_good hβ0 hβ1 FlatPred C_root hFlat_imp stop hK₀_C hK₀_comp hK₀_conn
              hK₀_pos hw₀ hst hflat hK₂_sub hK₂_pos hK₂_lo hK₂_hi b₀ (h2_good b₀ hb₀)
      · -- WIGGLY 6-CHILD BRANCH
        obtain ⟨Kc, rc, hKc_props, hrc_bounds, hrc_sum, hKc_sep⟩ :=
          wiggly_six_split hK₀_comp hK₀_conn hK₀_pos hβ0 hβ1 hε_pos hε_le32 hflat
        let lamc : Fin 6 → ℝ := fun c => rc c / d₀
        have hlam_lo : ∀ c, β ^ 2 / 8 ≤ lamc c := fun c =>
          (le_div_iff₀ hK₀_pos).mpr (hrc_bounds c).1
        have hlam_pos : ∀ c, 0 < lamc c := fun c => lt_of_lt_of_le (by positivity) (hlam_lo c)
        have hlam_sum : 1 + β ^ 2 / 4 ≤ ∑ c : Fin 6, lamc c := by
          dsimp only [lamc]; rw [← Finset.sum_div, le_div_iff₀ hK₀_pos]; exact hrc_sum
        set Z : ℝ := ∑ c : Fin 6, (lamc c) ^ (1 + g)
        have hZ_ge : 1 + β ^ 2 / 8 ≤ Z := wiggly_rpow_sum_ge hβ0 hβ1 hlam_lo hlam_sum
        have hZ_pos : 0 < Z := by nlinarith only [hZ_ge, sq_nonneg β]
        let wc : Fin 6 → ℝ := fun c => ((lamc c) ^ (1 + g) / Z) * w₀
        have hwc_pos : ∀ c, 0 < wc c := fun c =>
          mul_pos (div_pos (Real.rpow_pos_of_pos (hlam_pos c) _) hZ_pos) hw₀
        have hwc_sum : ∑ c : Fin 6, wc c = w₀ := by
          dsimp only [wc]; rw [← Finset.sum_mul, ← Finset.sum_div, div_self hZ_pos.ne', one_mul]
        have hKc_pos : ∀ c, 0 < Metric.diam (Kc c) := fun c =>
          lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (hrc_bounds c).1) (hrc_bounds c).2.1
        have hKc_hi : ∀ c, Metric.diam (Kc c) ≤ (1 - ε) * d₀ := fun c =>
          (hrc_bounds c).2.2.1.trans (hrc_bounds c).2.2.2
        have hchild_ex : ∀ c : Fin 6, ∃ L : List SplitLeaf,
            (L.map SplitLeaf.w).sum = wc c ∧
            L.Pairwise (LeavesSep β) ∧
            ∀ lf ∈ L, LeafGood β FlatPred stop (Kc c) (wc c) lf := fun c =>
          ih (Kc c) ((hKc_props c).1.trans hK₀_C) (hKc_props c).2.1 (hKc_props c).2.2
            (hKc_pos c) (wc c) (hwc_pos c) (hchild_fuel (Kc c) (hKc_hi c))
        choose Lc hLc_sum hLc_sep hLc_good using hchild_ex
        let liftWig : SplitLeaf → SplitLeaf := fun lf => { lf with wCount := lf.wCount + 1 }
        let Lall : List SplitLeaf :=
          (List.finRange 6).flatMap (fun c => (Lc c).map liftWig)
        refine ⟨Lall, ?_, ?_, ?_⟩
        · dsimp only [Lall]
          rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
          have hfn : (List.sum ∘ fun c : Fin 6 => (((Lc c).map liftWig).map SplitLeaf.w)) = wc := by
            funext c
            simp only [Function.comp_apply, List.map_map]
            have : SplitLeaf.w ∘ liftWig = SplitLeaf.w := rfl
            rw [this, hLc_sum c]
          rw [hfn]
          have hsum_eq : ((List.finRange 6).map wc).sum = ∑ c : Fin 6, wc c := by
            simp [Fin.sum_univ_six, List.finRange]; ring
          rw [hsum_eq, hwc_sum]
        · dsimp only [Lall]
          rw [List.pairwise_flatMap]
          refine ⟨fun c _ => List.pairwise_map.mpr ((hLc_sep c).imp fun h => h), ?_⟩
          refine (List.nodup_finRange 6).imp fun {c₁ c₂} hne => ?_
          intro a ha b hb
          obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
          obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
          intro x hx y hy
          have ha_sub : a₀.K ⊆ Kc c₁ := (hLc_good c₁ a₀ ha₀).1
          have hb_sub : b₀.K ⊆ Kc c₂ := (hLc_good c₂ b₀ hb₀).1
          have hda : Metric.diam a₀.K ≤ d₀ :=
            Metric.diam_mono (ha_sub.trans (hKc_props c₁).1) hK₀_comp.isBounded
          have hdb : Metric.diam b₀.K ≤ d₀ :=
            Metric.diam_mono (hb_sub.trans (hKc_props c₂).1) hK₀_comp.isBounded
          have hmax : max (Metric.diam a₀.K) (Metric.diam b₀.K) ≤ d₀ := max_le hda hdb
          calc (ε * β ^ 2 / 4) * max (Metric.diam a₀.K) (Metric.diam b₀.K)
              ≤ (ε * β ^ 2 / 4) * d₀ := mul_le_mul_of_nonneg_left hmax (by positivity)
            _ ≤ dist x y := hKc_sep c₁ c₂ hne x (ha_sub hx) y (hb_sub hy)
        · intro lf hlf
          obtain ⟨c, _, hlf_c⟩ := List.mem_flatMap.mp hlf
          obtain ⟨lf₀, hlf₀, rfl⟩ := List.mem_map.mp hlf_c
          exact liftWig_good hβ0 hβ1 FlatPred stop hK₀_comp hK₀_pos hw₀ hst
            (hKc_props c).1 (hKc_pos c) (hrc_bounds c).1 (hrc_bounds c).2.1 (hKc_hi c)
            hZ_ge lf₀ (hLc_good c lf₀ hlf₀)

/-! ### Part 6: Mean-Wiggly Hausdorff dimension lower bound -/

theorem mean_wiggly_dimH_ge {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 16)
    {C : Set ℂ} (hC_comp : IsCompact C) (hC_conn : IsConnected C) (hC_not_sub : ¬ C.Subsingleton)
    (FlatPred : ℂ → ℤ → Prop)
    (hFlat_imp : ∀ (K : Set ℂ), K ⊆ C → IsCompact K → IsConnected K →
      0 < Metric.diam K → IsFlat K β →
      ∀ x ∈ K, FlatPred x (scaleIdx (Metric.diam K)))
    {k₀ N₀ : ℤ} (hs₀_le_k₀ : scaleIdx (Metric.diam C) ≤ k₀) (hk₀N₀ : k₀ ≤ N₀)
    (hdens : ∀ x ∈ C, ∀ N : ℤ, N₀ ≤ N →
      ((Finset.Icc k₀ N).filter (fun s => FlatPred x s)).card * 12 ≤ (N - k₀).toNat) :
    ENNReal.ofReal (1 + wigglyGain β) ≤ dimH C := by
  set ε := wigglyEps β
  set g := wigglyGain β
  set Lβ := wigglyJump β
  have hε_pos : 0 < ε := wigglyEps_pos hβ0
  have hε_le : ε ≤ β ^ 2 / 4096 := wigglyEps_le hβ0
  have hg_pos : 0 < g := wigglyGain_pos hβ0 hβ1
  have hg_le_ε : g ≤ ε := wigglyGain_le_eps hβ0 hβ1
  have hLβ_ge2 : (2 : ℝ) ≤ (Lβ : ℝ) := by exact_mod_cast wigglyJump_ge_two β
  have hdC_pos : 0 < Metric.diam C := by
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ C, ∃ b ∈ C, a ≠ b := by
      by_contra h; push Not at h; exact hC_not_sub h
    exact lt_of_lt_of_le (dist_pos.mpr hab) (Metric.dist_le_diam_of_mem hC_comp.isBounded ha hb)
  set s₀ : ℤ := scaleIdx (Metric.diam C)
  -- Uniform log potential constant M_const depending only on β, k₀, C
  set D_init : ℝ := ((k₀ - s₀ : ℤ) : ℝ)
  have hD_init_nn : 0 ≤ D_init := by dsimp only [D_init]; exact_mod_cast sub_nonneg.mpr hs₀_le_k₀
  set C_pot : ℝ := (g + 4 * ε) * (3 * D_init) + (β ^ 2 / 16) * (6 * D_init)
  set M_const : ℝ := Real.exp C_pot / (Metric.diam C) ^ (1 + g)
  have hM_const_pos : 0 < M_const := by positivity
  -- Uniform 2D packing bound per cover ball:
  set δ_rel : ℝ := (ε * β ^ 2 / 4) * (β ^ 2 / 8)
  have hδ_rel_pos : 0 < δ_rel := by positivity
  set M_pack : ℕ := (2 * (Nat.ceil (2 / δ_rel) + 1) + 1) ^ 2
  have hM_pack_pos : (0 : ℝ) < (M_pack : ℝ) := by dsimp only [M_pack]; positivity
  -- Threshold radius r₀ for finite covers:
  set R_thresh : ℝ := min (Metric.diam C / 2) ((2 : ℝ) ^ (-N₀))
  have hR_thresh_pos : 0 < R_thresh := lt_min (half_pos hdC_pos) (by positivity)
  -- Key finite-cover lower bound:
  have hfin_cover : ∀ (F : Finset ℕ) (x : ℕ → ℂ) (ρ : ℕ → ℝ),
      (∀ n ∈ F, 0 < ρ n ∧ 2 * ρ n < R_thresh) →
      C ⊆ ⋃ n ∈ F, Metric.ball (x n) (2 * ρ n) →
      1 ≤ (M_pack : ℝ) * M_const * ∑ n ∈ F, (2 * ρ n) ^ (1 + g) := by
    intro F x ρ hρ hcov
    have hF_ne : F.Nonempty := by
      obtain ⟨c, hc⟩ := hC_conn.nonempty
      obtain ⟨n, hnF, _⟩ := Set.mem_iUnion₂.mp (hcov hc)
      exact ⟨n, hnF⟩
    obtain ⟨n_min, hn_minF, hn_min⟩ := F.exists_min_image (fun n => 2 * ρ n) hF_ne
    set δ_min : ℝ := 2 * ρ n_min
    have hδ_min_pos : 0 < δ_min := by linarith [(hρ n_min hn_minF).1]
    let stop : Set ℂ → Prop := fun K =>
      ∃ n ∈ F, (K ∩ Metric.ball (x n) (2 * ρ n)).Nonempty ∧ Metric.diam K ≤ 2 * ρ n
    have hstop_small : ∀ K : Set ℂ, K ⊆ C → K.Nonempty → Metric.diam K ≤ δ_min → stop K := by
      intro K hKC ⟨z, hzK⟩ hKd
      obtain ⟨n, hnF, hzn⟩ := Set.mem_iUnion₂.mp (hcov (hKC hzK))
      exact ⟨n, hnF, ⟨z, hzK, hzn⟩, hKd.trans (hn_min n hnF)⟩
    -- Notice `recursive_split_tree` asks `hstop_small` for ANY `K`, so wrap `stop'` with `¬ (K ⊆ C ∧ K.Nonempty) ∨ stop K`!
    let stop' : Set ℂ → Prop := fun K => (¬ K ⊆ C ∨ K = ∅) ∨ stop K
    have hstop'_small : ∀ K : Set ℂ, Metric.diam K ≤ δ_min → stop' K := fun K hKd => by
      by_cases h1 : K ⊆ C
      · by_cases h2 : K.Nonempty
        · exact Or.inr (hstop_small K h1 h2 hKd)
        · exact Or.inl (Or.inr (Set.not_nonempty_iff_eq_empty.mp h2))
      · exact Or.inl (Or.inl h1)
    have hnot_stop'_C : ¬ stop' C := by
      rintro ((h1 | h2) | ⟨n, hnF, _, hle⟩)
      · exact h1 subset_rfl
      · exact hC_conn.nonempty.ne_empty h2
      · have hlt : 2 * ρ n < Metric.diam C / 2 := (hρ n hnF).2.trans_le (min_le_left _ _)
        linarith
    obtain ⟨L, hL_sum, hL_sep, hL_good⟩ :=
      recursive_split_tree hβ0 hβ1 FlatPred C hFlat_imp
        stop' hδ_min_pos hstop'_small subset_rfl hC_comp hC_conn hdC_pos 1 zero_lt_one
    -- Every leaf `i : Fin L.length` satisfies `stop (L.get i).K` and `lf.w ≤ M_const * (diam lf.K)^(1+g)`.
    have hleaf_stop : ∀ i : Fin L.length,
        ∃ n ∈ F, ((L.get i).K ∩ Metric.ball (x n) (2 * ρ n)).Nonempty ∧
          Metric.diam (L.get i).K ≤ 2 * ρ n := fun i => by
      have hg := hL_good (L.get i) (List.get_mem L i)
      rcases hg.2.1 with (hnotC | hemp) | hst
      · exact (hnotC hg.1).elim
      · exact ((L.get i).hK_conn.nonempty.ne_empty hemp).elim
      · exact hst
    choose assign hassign_F hassign_hit hassign_diam using hleaf_stop
    -- Every leaf weight satisfies `(L.get i).w ≤ M_const * (2 * ρ (assign i)) ^ (1 + g)`!
    have hleaf_w : ∀ i : Fin L.length,
        (L.get i).w ≤ M_const * (2 * ρ (assign i)) ^ (1 + g) := by
      intro i
      set lf := L.get i
      have hgood := hL_good lf (List.get_mem L i)
      rcases hgood with ⟨hlf_C, _, _, hlf_nf3, hlf_supp, _, hlf_scale, hlf_log⟩
      set dl := Metric.diam lf.K
      set sl := scaleIdx dl
      have hdl_le_rho : dl ≤ 2 * ρ (assign i) := hassign_diam i
      have hdl_le_pow : dl ≤ (2 : ℝ) ^ (-N₀) :=
        hdl_le_rho.trans ((hρ (assign i) (hassign_F i)).2.le.trans (min_le_right _ _))
      have hN₀_le_sl : N₀ ≤ sl := scaleIdx_ge_of_le_zpow lf.hd_pos hdl_le_pow
      have hk₀_le_sl : k₀ ≤ sl := hk₀N₀.trans hN₀_le_sl
      have hs₀_le_sl : s₀ ≤ sl := hs₀_le_k₀.trans hk₀_le_sl
      obtain ⟨x₀, hx₀K⟩ := lf.hK_conn.nonempty
      have hx₀C : x₀ ∈ C := hlf_C hx₀K
      -- Split `∑_{s ∈ Icc s₀ sl} lf.nfCount s` at `k₀`:
      set S_nf : ℕ := (Finset.Icc s₀ sl).sum lf.nfCount
      set S_lo : ℕ := ((Finset.Icc s₀ sl).filter (fun s => s < k₀)).sum lf.nfCount
      set S_hi : ℕ := ((Finset.Icc s₀ sl).filter (fun s => k₀ ≤ s)).sum lf.nfCount
      have hS_split : S_nf = S_lo + S_hi := by
        dsimp only [S_nf, S_lo, S_hi]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc s₀ sl) (fun s => s < k₀)]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext s; simp only [Finset.mem_filter, not_lt]
      have hS_lo_le : (S_lo : ℝ) ≤ 3 * D_init := by
        have hsub : (Finset.Icc s₀ sl).filter (fun s => s < k₀) ⊆ Finset.Ico s₀ k₀ := by
          intro s hs; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hs ⊢
          exact ⟨hs.1.1, hs.2⟩
        have hsum1 : S_lo ≤ (Finset.Ico s₀ k₀).sum (fun _ => 3) := by
          calc S_lo ≤ ((Finset.Icc s₀ sl).filter (fun s => s < k₀)).sum (fun _ => 3) :=
                Finset.sum_le_sum fun s _ => hlf_nf3 s
            _ ≤ (Finset.Ico s₀ k₀).sum (fun _ => 3) := Finset.sum_le_sum_of_subset hsub
        rw [Finset.sum_const, Int.card_Ico, smul_eq_mul] at hsum1
        have hcast : ((k₀ - s₀).toNat : ℝ) = D_init := by
          dsimp only [D_init]
          have : ((k₀ - s₀).toNat : ℤ) = k₀ - s₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hs₀_le_k₀)
          exact_mod_cast this
        have hreal : (S_lo : ℝ) ≤ ((k₀ - s₀).toNat : ℝ) * 3 := by exact_mod_cast hsum1
        linarith
      have hS_hi_le : (S_hi : ℝ) ≤ (((sl - k₀ : ℤ) : ℝ)) / 4 := by
        set T := (Finset.Icc k₀ sl).filter (fun s => FlatPred x₀ s)
        have hsub : ((Finset.Icc s₀ sl).filter (fun s => k₀ ≤ s)).filter (fun s => 0 < lf.nfCount s) ⊆ T := by
          intro s hs
          simp only [Finset.mem_filter, Finset.mem_Icc, T] at hs ⊢
          exact ⟨⟨hs.1.2, hs.1.1.2⟩, (hlf_supp s hs.2).2.2 x₀ hx₀K⟩
        have hsum0 : S_hi = (((Finset.Icc s₀ sl).filter (fun s => k₀ ≤ s)).filter
            (fun s => 0 < lf.nfCount s)).sum lf.nfCount := by
          dsimp only [S_hi]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot => ?_
          simp only [Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hs hnot
          exact hnot hs
        have hsum1 : S_hi ≤ T.card * 3 := by
          rw [hsum0]
          calc (((Finset.Icc s₀ sl).filter (fun s => k₀ ≤ s)).filter
                  (fun s => 0 < lf.nfCount s)).sum lf.nfCount
              ≤ (((Finset.Icc s₀ sl).filter (fun s => k₀ ≤ s)).filter
                  (fun s => 0 < lf.nfCount s)).sum (fun _ => 3) :=
                Finset.sum_le_sum fun s _ => hlf_nf3 s
            _ ≤ T.sum (fun _ => 3) := Finset.sum_le_sum_of_subset hsub
            _ = T.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        have hd_nat : T.card * 12 ≤ (sl - k₀).toNat := hdens x₀ hx₀C sl hN₀_le_sl
        have hcast : ((sl - k₀).toNat : ℝ) = ((sl - k₀ : ℤ) : ℝ) := by
          have : ((sl - k₀).toNat : ℤ) = sl - k₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hk₀_le_sl)
          exact_mod_cast this
        have h1 : (S_hi : ℝ) ≤ (T.card : ℝ) * 3 := by exact_mod_cast hsum1
        have h2 : (T.card : ℝ) * 12 ≤ ((sl - k₀).toNat : ℝ) := by exact_mod_cast hd_nat
        linarith
      set D_sl : ℝ := ((sl - k₀ : ℤ) : ℝ)
      have hD_sl_nn : 0 ≤ D_sl := by dsimp only [D_sl]; exact_mod_cast sub_nonneg.mpr hk₀_le_sl
      have hS_nf_le : (S_nf : ℝ) ≤ 3 * D_init + D_sl / 4 := by
        rw [hS_split]; push_cast; linarith
      have hscale_real : D_sl ≤ 2 * (S_nf : ℝ) + (lf.gdCount : ℝ) + (Lβ : ℝ) * (lf.wCount : ℝ) := by
        have h1 : (sl - k₀ : ℤ) ≤ sl - s₀ := by omega
        have h2 : (sl - k₀ : ℤ) ≤ 2 * (S_nf : ℤ) + (lf.gdCount : ℤ) + (Lβ : ℤ) * (lf.wCount : ℤ) :=
          h1.trans hlf_scale
        dsimp only [D_sl]
        exact_mod_cast h2
      have hgw_ge : (D_sl / 2 - 6 * D_init) / (Lβ : ℝ) ≤ (lf.gdCount : ℝ) + (lf.wCount : ℝ) := by
        have hLβ_ge1 : (1 : ℝ) ≤ (Lβ : ℝ) := by linarith
        have h1 : D_sl / 2 - 6 * D_init ≤ (lf.gdCount : ℝ) + (Lβ : ℝ) * (lf.wCount : ℝ) := by linarith
        have h2 : (lf.gdCount : ℝ) + (Lβ : ℝ) * (lf.wCount : ℝ) ≤
            (Lβ : ℝ) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ)) := by nlinarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Lβ : ℝ))]
        linarith
      have hcoeff : (g + 4 * ε) / 4 - (β ^ 2 / 16) / (2 * (Lβ : ℝ)) ≤ 0 := by
        have hε_def : ε = β ^ 2 / (2048 * (Lβ : ℝ)) := rfl
        have h1 : g + 4 * ε ≤ 5 * ε := by linarith
        have h2 : (5 * ε) / 4 = 5 * β ^ 2 / (8192 * (Lβ : ℝ)) := by rw [hε_def]; ring
        have h3 : (β ^ 2 / 16) / (2 * (Lβ : ℝ)) = 256 * β ^ 2 / (8192 * (Lβ : ℝ)) := by ring
        have hpos : (0 : ℝ) < 8192 * (Lβ : ℝ) := by positivity
        have h4 : 5 * β ^ 2 / (8192 * (Lβ : ℝ)) ≤ 256 * β ^ 2 / (8192 * (Lβ : ℝ)) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg β]) hpos.le
        linarith
      have hlog_bd : Real.log (lf.w / dl ^ (1 + g)) - Real.log (1 / (Metric.diam C) ^ (1 + g)) ≤ C_pot := by
        have hterm1 : (g + 4 * ε) * (S_nf : ℝ) ≤ (g + 4 * ε) * (3 * D_init) + ((g + 4 * ε) / 4) * D_sl := by
          have := mul_le_mul_of_nonneg_left hS_nf_le (by positivity : 0 ≤ g + 4 * ε)
          linarith
        have hterm2 : (β ^ 2 / 16) * ((D_sl / 2 - 6 * D_init) / (Lβ : ℝ)) ≤
            (β ^ 2 / 16) * ((lf.gdCount : ℝ) + (lf.wCount : ℝ)) :=
          mul_le_mul_of_nonneg_left hgw_ge (by positivity)
        have hterm3 : (β ^ 2 / 16) * ((D_sl / 2 - 6 * D_init) / (Lβ : ℝ)) =
            ((β ^ 2 / 16) / (2 * (Lβ : ℝ))) * D_sl - (β ^ 2 / 16) * (6 * D_init) / (Lβ : ℝ) := by ring
        have hterm4 : (β ^ 2 / 16) * (6 * D_init) / (Lβ : ℝ) ≤ (β ^ 2 / 16) * (6 * D_init) :=
          div_le_self (by positivity) (by linarith)
        have hmul_D : ((g + 4 * ε) / 4 - (β ^ 2 / 16) / (2 * (Lβ : ℝ))) * D_sl ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hcoeff hD_sl_nn
        dsimp only [C_pot]
        linarith
      have hdiv_le : lf.w / dl ^ (1 + g) ≤ M_const := by
        have hdl_pow_pos : 0 < dl ^ (1 + g) := Real.rpow_pos_of_pos lf.hd_pos _
        have hlf_ratio_pos : 0 < lf.w / dl ^ (1 + g) := div_pos lf.hw_pos hdl_pow_pos
        have hdC_pow_pos : 0 < (Metric.diam C) ^ (1 + g) := Real.rpow_pos_of_pos hdC_pos _
        have hC_ratio_pos : 0 < 1 / (Metric.diam C) ^ (1 + g) := div_pos zero_lt_one hdC_pow_pos
        have hlog_eq : Real.log ((lf.w / dl ^ (1 + g)) / (1 / (Metric.diam C) ^ (1 + g))) ≤ C_pot := by
          rw [Real.log_div hlf_ratio_pos.ne' hC_ratio_pos.ne']
          exact hlog_bd
        have hexp := Real.exp_le_exp.mpr hlog_eq
        rw [Real.exp_log (div_pos hlf_ratio_pos hC_ratio_pos)] at hexp
        have hsimp : (lf.w / dl ^ (1 + g)) / (1 / (Metric.diam C) ^ (1 + g)) =
            (lf.w / dl ^ (1 + g)) * (Metric.diam C) ^ (1 + g) := by
          field_simp [hdC_pow_pos.ne']
        rw [hsimp] at hexp
        dsimp only [M_const]
        rwa [le_div_iff₀ hdC_pow_pos]
      have hdl_rpow : dl ^ (1 + g) ≤ (2 * ρ (assign i)) ^ (1 + g) :=
        Real.rpow_le_rpow lf.hd_pos.le hdl_le_rho (by linarith)
      calc lf.w = (lf.w / dl ^ (1 + g)) * dl ^ (1 + g) := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos lf.hd_pos _).ne']
        _ ≤ M_const * (2 * ρ (assign i)) ^ (1 + g) :=
            mul_le_mul hdiv_le hdl_rpow (Real.rpow_pos_of_pos lf.hd_pos _).le hM_const_pos.le
    -- For each `n ∈ F`, at most `M_pack` leaves are assigned to `n`!
    have hpack : ∀ n ∈ F, ((Finset.univ : Finset (Fin L.length)).filter (fun i => assign i = n)).card ≤ M_pack := by
      intro n hnF
      set Sn := (Finset.univ : Finset (Fin L.length)).filter (fun i => assign i = n)
      have hpick : ∀ i : Fin L.length, ∃ z : ℂ, z ∈ (L.get i).K ∧
          (assign i = n → dist z (x n) < 2 * ρ n) := fun i => by
        by_cases h : assign i = n
        · obtain ⟨z, hzK, hzB⟩ := hassign_hit i
          rw [h] at hzB
          exact ⟨z, hzK, fun _ => Metric.mem_ball.mp hzB⟩
        · obtain ⟨z, hzK⟩ := (L.get i).hK_conn.nonempty
          exact ⟨z, hzK, fun h' => (h h').elim⟩
      choose z hzK hzB using hpick
      have hdiam_lo : ∀ i ∈ Sn, (β ^ 2 / 8) * (2 * ρ n) < Metric.diam (L.get i).K := by
        intro i hi
        have hassign_eq : assign i = n := (Finset.mem_filter.mp hi).2
        have hgood := hL_good (L.get i) (List.get_mem L i)
        rcases hgood.2.2.1 with ⟨hstC, _⟩ | ⟨P, hP1, hP2, hP3, hP4⟩
        · exact (hnot_stop'_C hstC).elim
        · have hP_hit : (P ∩ Metric.ball (x n) (2 * ρ n)).Nonempty := by
            obtain ⟨w, hwK, hwB⟩ := hassign_hit i
            rw [hassign_eq] at hwB
            exact ⟨w, hP1 hwK, hwB⟩
          have hP_gt : 2 * ρ n < Metric.diam P := by
            by_contra hle; push Not at hle
            exact hP3 (Or.inr ⟨n, hnF, hP_hit, hle⟩)
          have hmul : (β ^ 2 / 8) * (2 * ρ n) < (β ^ 2 / 8) * Metric.diam P :=
            mul_lt_mul_of_pos_left hP_gt (by positivity)
          exact hmul.trans_le hP4
      have hR_pos : 0 < 2 * ρ n := by linarith [(hρ n hnF).1]
      have hδ_pos : 0 < δ_rel * (2 * ρ n) := mul_pos hδ_rel_pos hR_pos
      have hin : ∀ i ∈ Sn, dist (z i) (x n) ≤ 2 * ρ n := fun i hi =>
        (hzB i (Finset.mem_filter.mp hi).2).le
      have hsep : ∀ i ∈ Sn, ∀ j ∈ Sn, i ≠ j → δ_rel * (2 * ρ n) ≤ dist (z i) (z j) := by
        intro i hi j hj hij
        have hpw : LeavesSep β (L.get i) (L.get j) := by
          have hpair := List.pairwise_iff_get.mp hL_sep
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hpair i j hlt
          · exact leavesSep_symm (hpair j i hgt)
        have hmax : (β ^ 2 / 8) * (2 * ρ n) ≤
            max (Metric.diam (L.get i).K) (Metric.diam (L.get j).K) :=
          (hdiam_lo i hi).le.trans (le_max_left _ _)
        calc δ_rel * (2 * ρ n)
            = (ε * β ^ 2 / 4) * ((β ^ 2 / 8) * (2 * ρ n)) := by dsimp only [δ_rel]; ring
          _ ≤ (ε * β ^ 2 / 4) * max (Metric.diam (L.get i).K) (Metric.diam (L.get j).K) :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
          _ ≤ dist (z i) (z j) := hpw (z i) (hzK i) (z j) (hzK j)
      have hcard := card_separated_in_closedBall Sn z (x n) hR_pos.le hδ_pos hin hsep
      have hρn_ne : ρ n ≠ 0 := (hρ n hnF).1.ne'
      have hratio : 2 * (2 * ρ n) / (δ_rel * (2 * ρ n)) = 2 / δ_rel := by
        field_simp [hρn_ne, hδ_rel_pos.ne']
      rwa [hratio] at hcard
    -- Sum leaf weights grouped by `assign i ∈ F`:
    have hsum_fin : ∑ i : Fin L.length, (L.get i).w = 1 := by
      have h1 : ∑ i : Fin L.length, (L.get i).w = (L.map SplitLeaf.w).sum := by
        have hmap : L.map SplitLeaf.w = List.ofFn (fun i : Fin L.length => (L.get i).w) := by
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2; simp
        rw [hmap, List.sum_ofFn]
      rw [h1, hL_sum]
    calc (1 : ℝ) = ∑ i : Fin L.length, (L.get i).w := hsum_fin.symm
      _ = ∑ n ∈ F, ∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => assign i = n),
            (L.get i).w := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (fun i _ => hassign_F i) _
      _ ≤ ∑ n ∈ F, ∑ i ∈ (Finset.univ : Finset (Fin L.length)).filter (fun i => assign i = n),
            (M_const * (2 * ρ n) ^ (1 + g)) := by
          refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i hi => ?_
          have heq : assign i = n := (Finset.mem_filter.mp hi).2
          simpa only [heq] using hleaf_w i
      _ = ∑ n ∈ F, (((Finset.univ : Finset (Fin L.length)).filter (fun i => assign i = n)).card : ℝ) *
            (M_const * (2 * ρ n) ^ (1 + g)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, (M_pack : ℝ) * (M_const * (2 * ρ n) ^ (1 + g)) := by
          refine Finset.sum_le_sum fun n hnF => ?_
          have hc : (((Finset.univ : Finset (Fin L.length)).filter (fun i => assign i = n)).card : ℝ) ≤
              (M_pack : ℝ) := by exact_mod_cast hpack n hnF
          exact mul_le_mul_of_nonneg_right hc (by
            have : 0 < 2 * ρ n := by linarith [(hρ n hnF).1]
            positivity)
      _ = (M_pack : ℝ) * M_const * ∑ n ∈ F, (2 * ρ n) ^ (1 + g) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  -- Convert finite-cover bound into `0 < μH[1 + g] C` and then `ENNReal.ofReal (1 + g) ≤ dimH C`!
  borelize ℂ
  set d_nn : ℝ≥0 := ⟨1 + g, by linarith⟩
  have hd_eq : ENNReal.ofReal (1 + g) = (d_nn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by linarith)]; rfl
  rw [hd_eq]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hzero
  -- From `μH[1 + g] C = 0`, extract a cover with diameter `≤ R_thresh / 8` and `∑' ediam^(1+g)` tiny!
  set r₀ : ℝ := R_thresh / 8
  have hr₀_pos : 0 < r₀ := by positivity
  set c_target : ℝ := 1 / ((M_pack : ℝ) * M_const * 4 ^ (1 + g))
  have hc_target_pos : 0 < c_target := by positivity
  have hle_sup := le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) =>
    ⨅ (t : ℕ → Set ℂ) (_ : C ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ r),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d_nn : ℝ))
    (ENNReal.ofReal r₀) (ENNReal.ofReal_pos.mpr hr₀_pos)
  rw [← Measure.hausdorffMeasure_apply, hzero] at hle_sup
  have hinf_lt : (⨅ (t : ℕ → Set ℂ) (_ : C ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ ENNReal.ofReal r₀),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d_nn : ℝ)) <
      ENNReal.ofReal (c_target / 2) :=
    lt_of_le_of_lt hle_sup (ENNReal.ofReal_pos.mpr (half_pos hc_target_pos))
  simp only [iInf_lt_iff] at hinf_lt
  obtain ⟨t, ht_cov, ht_diam, ht_sum⟩ := hinf_lt
  -- Perturb each nonempty `t n` by `η_n` so open balls `ball (x n) (2 * ρ n)` cover `C`!
  set η : ℝ := min (c_target / 4) ((R_thresh / 8) ^ (1 + g))
  have hη_pos : 0 < η := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  let x : ℕ → ℂ := fun n => if h : (t n).Nonempty then h.some else 0
  let δn : ℕ → ℝ := fun n => (η / (2 : ℝ) ^ (n + 1)) ^ ((1 : ℝ) / (1 + g))
  have hδn_pos : ∀ n, 0 < δn n := fun n => Real.rpow_pos_of_pos (by positivity) _
  have hδn_pow : ∀ n, (δn n) ^ (1 + g) = η / (2 : ℝ) ^ (n + 1) := fun n => by
    dsimp only [δn]
    rw [← Real.rpow_mul (by positivity : 0 ≤ η / (2 : ℝ) ^ (n + 1)),
      one_div_mul_cancel (by linarith : (1 + g) ≠ 0), Real.rpow_one]
  have hδn_le : ∀ n, δn n ≤ R_thresh / 8 := fun n => by
    have h1 : (δn n) ^ (1 + g) ≤ (R_thresh / 8) ^ (1 + g) := by
      rw [hδn_pow n]
      have h2 : η / (2 : ℝ) ^ (n + 1) ≤ η :=
        div_le_self hη_pos.le (one_le_pow₀ (by norm_num))
      exact h2.trans (min_le_right _ _)
    by_contra hgt; push Not at hgt
    have hlt := Real.rpow_lt_rpow (by positivity) hgt (by linarith : 0 < 1 + g)
    linarith
  let ρ : ℕ → ℝ := fun n => Metric.diam (t n) + δn n
  have hρ_pos : ∀ n, 0 < ρ n := fun n => by
    dsimp only [ρ]; linarith [Metric.diam_nonneg (s := t n), hδn_pos n]
  have hdiam_le_r₀ : ∀ n, Metric.diam (t n) ≤ r₀ := fun n => by
    have h1 := ht_diam n
    rw [Metric.diam]
    exact ENNReal.toReal_le_of_le_ofReal hr₀_pos.le h1
  have h2ρ_lt : ∀ n, 2 * ρ n < R_thresh := fun n => by
    have h1 : Metric.diam (t n) ≤ R_thresh / 8 := hdiam_le_r₀ n
    dsimp only [ρ]; linarith only [h1, hδn_le n, hR_thresh_pos]
  have hball_cov : C ⊆ ⋃ n : {n : ℕ // (t n).Nonempty}, Metric.ball (x n.1) (2 * ρ n.1) := by
    intro z hz
    obtain ⟨n, hzn⟩ := Set.mem_iUnion.mp (ht_cov hz)
    refine Set.mem_iUnion.mpr ⟨⟨n, ⟨z, hzn⟩⟩, ?_⟩
    rw [Metric.mem_ball]
    have hx_mem : x n ∈ t n := by dsimp only [x]; rw [dite_eq_left ⟨z, hzn⟩]; exact Nonempty.some_mem ⟨z, hzn⟩
    have hbnd : Bornology.IsBounded (t n) :=
      Metric.isBounded_iff_ediam_ne_top.mpr ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne
    have hdist : dist z (x n) ≤ Metric.diam (t n) := Metric.dist_le_diam_of_mem hbnd hzn hx_mem
    dsimp only [ρ]; linarith only [hdist, hδn_pos n, Metric.diam_nonneg (s := t n)]
  obtain ⟨F_sub, hF_cov⟩ := hC_comp.elim_finite_subcover
    (fun n : {n : ℕ // (t n).Nonempty} => Metric.ball (x n.1) (2 * ρ n.1))
    (fun _ => Metric.isOpen_ball) hball_cov
  set F : Finset ℕ := F_sub.image Subtype.val
  have hF_cov' : C ⊆ ⋃ n ∈ F, Metric.ball (x n) (2 * ρ n) := by
    intro z hz
    obtain ⟨m, hmF, hzm⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
    exact Set.mem_iUnion₂.mpr ⟨m.1, Finset.mem_image_of_mem _ hmF, hzm⟩
  have hF_ne : ∀ n ∈ F, (t n).Nonempty := by
    intro n hnF
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hnF
    exact m.2
  have hlow := hfin_cover F x ρ (fun n _ => ⟨hρ_pos n, h2ρ_lt n⟩) hF_cov'
  -- Bound `∑ n ∈ F, (2 * ρ n) ^ (1 + g)` using `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)`:
  have hsum_ρ : ∑ n ∈ F, (2 * ρ n) ^ (1 + g) ≤
      4 ^ (1 + g) * ((∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g)) + η) := by
    have hstep : ∀ n ∈ F, (2 * ρ n) ^ (1 + g) ≤
        4 ^ (1 + g) * ((Metric.diam (t n)) ^ (1 + g) + η / (2 : ℝ) ^ (n + 1)) := by
      intro n _
      have ha : 0 ≤ Metric.diam (t n) := Metric.diam_nonneg
      have hb : 0 ≤ δn n := (hδn_pos n).le
      have hmax : ρ n ≤ 2 * max (Metric.diam (t n)) (δn n) := by
        dsimp only [ρ]; linarith [le_max_left (Metric.diam (t n)) (δn n),
          le_max_right (Metric.diam (t n)) (δn n)]
      have h4 : 2 * ρ n ≤ 4 * max (Metric.diam (t n)) (δn n) := by linarith
      have hp1 : (2 * ρ n) ^ (1 + g) ≤ (4 * max (Metric.diam (t n)) (δn n)) ^ (1 + g) :=
        Real.rpow_le_rpow (by linarith [hρ_pos n]) h4 (by linarith)
      rw [Real.mul_rpow (by norm_num) (le_max_of_le_left ha)] at hp1
      have hmax_pow : (max (Metric.diam (t n)) (δn n)) ^ (1 + g) ≤
          (Metric.diam (t n)) ^ (1 + g) + (δn n) ^ (1 + g) := by
        rcases le_total (Metric.diam (t n)) (δn n) with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg ha (1 + g)]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hb (1 + g)]
      rw [hδn_pow n] at hmax_pow
      calc (2 * ρ n) ^ (1 + g)
          ≤ 4 ^ (1 + g) * (max (Metric.diam (t n)) (δn n)) ^ (1 + g) := hp1
        _ ≤ 4 ^ (1 + g) * ((Metric.diam (t n)) ^ (1 + g) + η / (2 : ℝ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    have hgeom : ∑ n ∈ F, η / (2 : ℝ) ^ (n + 1) ≤ η := by
      have hsum_range : ∀ M : ℕ, ∑ n ∈ Finset.range M, ((1 / 2 : ℝ) ^ (n + 1)) = 1 - (1 / 2 : ℝ) ^ M := by
        intro M; induction M with
        | zero => simp
        | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range F
      calc ∑ n ∈ F, η / (2 : ℝ) ^ (n + 1)
          = η * ∑ n ∈ F, (1 / 2 : ℝ) ^ (n + 1) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by
              rw [one_div_pow, div_eq_mul_inv, one_div]
        _ ≤ η * ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hM fun _ _ _ => by positivity) hη_pos.le
        _ = η * (1 - (1 / 2 : ℝ) ^ M) := by rw [hsum_range M]
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) M]) hη_pos.le
        _ = η := mul_one η
    calc ∑ n ∈ F, (2 * ρ n) ^ (1 + g)
        ≤ ∑ n ∈ F, 4 ^ (1 + g) * ((Metric.diam (t n)) ^ (1 + g) + η / (2 : ℝ) ^ (n + 1)) :=
          Finset.sum_le_sum hstep
      _ = 4 ^ (1 + g) * ((∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g)) + ∑ n ∈ F, η / (2 : ℝ) ^ (n + 1)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 4 ^ (1 + g) * ((∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g)) + η) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Compare `∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g)` with `ht_sum`:
  have hsum_diam : ∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g) < c_target / 2 := by
    have hfin_enn : ∑ n ∈ F, ENNReal.ofReal ((Metric.diam (t n)) ^ (1 + g)) < ENNReal.ofReal (c_target / 2) := by
      calc ∑ n ∈ F, ENNReal.ofReal ((Metric.diam (t n)) ^ (1 + g))
          = ∑ n ∈ F, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d_nn : ℝ) := by
            refine Finset.sum_congr rfl fun n hnF => ?_
            have hne : (t n).Nonempty := hF_ne n hnF
            rw [ciSup_pos hne]
            have hne_top : Metric.ediam (t n) ≠ ⊤ := ((ht_diam n).trans_lt ENNReal.ofReal_lt_top).ne
            change ENNReal.ofReal (Metric.diam (t n) ^ (1 + g)) = Metric.ediam (t n) ^ (1 + g)
            rw [Metric.diam, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith only [hg_pos]),
              ENNReal.ofReal_toReal hne_top]
        _ ≤ ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (d_nn : ℝ) :=
            sum_le_tsum F
        _ < ENNReal.ofReal (c_target / 2) := ht_sum
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg Metric.diam_nonneg _)] at hfin_enn
    exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hc_target_pos)).mp hfin_enn
  have hη_le : η ≤ c_target / 4 := min_le_left _ _
  have htotal : (M_pack : ℝ) * M_const * ∑ n ∈ F, (2 * ρ n) ^ (1 + g) < 1 := by
    have h1 : (M_pack : ℝ) * M_const * 4 ^ (1 + g) * ((∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g)) + η) <
        (M_pack : ℝ) * M_const * 4 ^ (1 + g) * c_target := by
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h2 : (M_pack : ℝ) * M_const * 4 ^ (1 + g) * c_target = 1 := by
      dsimp only [c_target]; field_simp [hM_pack_pos.ne', hM_const_pos.ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (1 + g)).ne']
    have h3 : (M_pack : ℝ) * M_const * ∑ n ∈ F, (2 * ρ n) ^ (1 + g) ≤
        (M_pack : ℝ) * M_const * 4 ^ (1 + g) * ((∑ n ∈ F, (Metric.diam (t n)) ^ (1 + g)) + η) := by
      have := mul_le_mul_of_nonneg_left hsum_ρ (mul_nonneg hM_pack_pos.le hM_const_pos.le)
      linarith
    linarith
  linarith

end

end Conjectures.BrownianBuriedPoints.ExposedMeanWiggly

