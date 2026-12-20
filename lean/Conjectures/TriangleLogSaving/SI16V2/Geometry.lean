import Conjectures.TriangleLogSaving.SI16V2.Basic

namespace Sixteen
open MeasureTheory Real Filter
open scoped Topology
noncomputable section

def spanY (u H : ℝ) (B : ℝ → ℝ) := Set.Icc (Y B u) (Y B (u+H))
def invY (u H : ℝ) (B : ℝ → ℝ) := Function.invFunOn (Y B) (J u H)
def modulus (D : ℕ → ℝ) := 8 * (2*D 3 + D 2)

variable {D : ℕ → ℝ} {u H X y z x : ℝ} {B : ℝ → ℝ}

lemma modulus_pos (hD : ∀ i : ℕ, 0 < D i) : 0 < modulus D := by
  unfold modulus
  have := hD 3
  have := hD 2
  positivity

lemma Slice.ydiff (h : Slice D X u H B) : Differentiable ℝ (Y B) :=
  fun x => (dY h.smooth x).differentiableAt

lemma Slice.scont (h : Slice D X u H B) : Continuous (speed B) := by
  have h₂ : ContDiff ℝ (1+1) B := by convert h.smooth 2 using 1; norm_num
  have hc : ContDiff ℝ 1 (Y B) := h₂.deriv'.neg.exp
  exact continuous_const.mul (hc.continuous_deriv (by norm_num))

lemma Slice.slope (h : Slice D X u H B) {L U : ℝ}
    (hs : ∀ t ∈ J u H, L ≤ speed B t ∧ speed B t ≤ U)
    (hy : y ∈ J u H) (hz : z ∈ J u H) (hyz : y ≤ z) :
    L*(z-y) ≤ 2*π*(Y B z-Y B y) ∧ 2*π*(Y B z-Y B y) ≤ U*(z-y) := by
  rcases hyz.eq_or_lt with he|he
  · subst z; simp
  obtain ⟨c,hc,hd⟩ := exists_deriv_eq_slope (Y B) he h.ycont.continuousOn h.ydiff.differentiableOn
  have h' := hs c ⟨hy.1.trans hc.1.le,hc.2.le.trans hz.2⟩
  rw [← (eq_div_iff (sub_ne_zero.mpr he.ne')).mp hd,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h'.1 (by linarith),
    mul_le_mul_of_nonneg_right h'.2 (by linarith)⟩

lemma Slice.sec (h : Slice D X u H B) (hy : y ∈ J u H) (hz : z ∈ J u H) (hyz : y ≤ z) :
    Y B z-Y B y ≤ z-y ∧ z-y ≤ 16*(Y B z-Y B y) := by
  have hl := sub_nonneg.mpr (h.ymono.monotoneOn hy hz hyz)
  obtain ⟨h₁,h₂⟩ := h.slope h.bounds hy hz hyz
  constructor <;> linarith only [hl,h₁,h₂,mul_le_mul_of_nonneg_right pi_gt_three.le hl,
    mul_le_mul_of_nonneg_right pi_le_four hl]

lemma Slice.abs_sec (h : Slice D X u H B) (hy : y ∈ J u H) (hz : z ∈ J u H) :
    |Y B z-Y B y| ≤ |z-y| ∧ |z-y| ≤ 16*|Y B z-Y B y| := by
  rcases le_total y z with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr (h.ymono.monotoneOn hy hz h'))]
    exact h.sec hy hz h'
  · rw [abs_sub_comm,abs_sub_comm z y,abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonneg (sub_nonneg.mpr (h.ymono.monotoneOn hz hy h'))]
    exact h.sec hz hy h'

lemma Slice.length (h : Slice D X u H B) :
    Y B (u+H)-Y B u ≤ H ∧ H ≤ 16*X := by
  have hd := h.sec h.left h.right (show u ≤ u+H from h.right.1)
  constructor <;> linarith only [hd.1,hd.2,h.lo,h.hi]

lemma Slice.inverse (h : Slice D X u H B) (hx : x ∈ spanY u H B) :
    invY u H B x ∈ J u H ∧ Y B (invY u H B x) = x :=
  Function.invFunOn_pos (intermediate_value_Icc (show u ≤ u+H from h.right.1)
    h.ycont.continuousOn hx)

lemma Slice.inv_unique (h : Slice D X u H B) (hy : y ∈ J u H) :
    invY u H B (Y B y) = y :=
  h.ymono.injOn.leftInvOn_invFunOn hy

lemma Slice.inv_deriv (h : Slice D X u H B)
    (hx : x ∈ Set.Ioo (Y B u) (Y B (u+H))) :
    HasDerivAt (invY u H B) (2*π/speed B (invY u H B x)) x := by
  let f := invY u H B
  have hx' := h.inverse (Set.Ioo_subset_Icc_self hx)
  have he : ∀ᶠ t in 𝓝 x, t ∈ spanY u H B :=
    Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Set.Ioo_subset_Icc_self
  have hc : ContinuousAt f x := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he, Metric.ball_mem_nhds x (show 0 < ε/16 by positivity)] with t ht ht'
    obtain ⟨ht₁,ht₂⟩ := h.inverse ht
    have hh := (h.abs_sec hx'.1 ht₁).2
    rw [hx'.2,ht₂] at hh
    rw [Metric.mem_ball,Real.dist_eq] at ht'
    rw [Real.dist_eq]
    exact hh.trans_lt (by linarith)
  have hp : 0 < deriv (Y B) (f x) := by
    have hv : 5/7 ≤ 2*π*deriv (Y B) (f x) := (h.bounds _ hx'.1).1
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hv) (by positivity)
  have hh := HasDerivAt.of_local_left_inverse hc (h.ydiff (f x)).hasDerivAt hp.ne'
    (he.mono fun t ht => (h.inverse ht).2)
  refine hh.congr_deriv ?_
  change (deriv (Y B) (f x))⁻¹ = 2*π/(2*π*deriv (Y B) (f x))
  field_simp

lemma Slice.curv_lip (h : Slice D X u H B) (hy : y ∈ J u H) (hz : z ∈ J u H) :
    |iteratedDeriv 2 B z - iteratedDeriv 2 B y| ≤ (D 3 / X^2)*|z-y| := by
  have hd := SixteenModel.iteratedDeriv_succ_hasDerivAt (n := 2) (h.smooth 3)
  have hb (t) (ht : t ∈ J u H) : ‖deriv (iteratedDeriv 2 B) t‖ ≤ D 3 / X^2 := by
    rw [(hd t).deriv,Real.norm_eq_abs]
    simpa only [show (1:ℤ)-((3:ℕ):ℤ) = -((2:ℕ):ℤ) by norm_num, zpow_neg,zpow_natCast,
      div_eq_mul_inv] using h.jets 3 (by decide) t ht
  simpa only [Real.norm_eq_abs] using
    (convex_Icc u (u+H)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hd t).differentiableAt) hb hy hz

lemma Slice.speed_lip (h : Slice D X u H B) (hy : y ∈ J u H) (hz : z ∈ J u H) :
    |speed B z-speed B y| ≤ (modulus D/X)*|z-y| := by
  have hx := h.xp
  have ha : |iteratedDeriv 2 B y| ≤ D 2/X := by
    simpa only [show (1:ℤ)-((2:ℕ):ℤ) = -1 by norm_num,zpow_neg_one,div_eq_mul_inv] using
      h.jets 2 le_rfl y hy
  have hl := h.curv_lip hy hz
  have hh := (h.abs_sec hy hz).1
  have hb := mul_le_mul hl (h.range hz).2 (show 0 ≤ Y B z from (exp_pos _).le)
    ((abs_nonneg _).trans hl)
  have hd := mul_le_mul ha hh (abs_nonneg _) ((abs_nonneg _).trans ha)
  have he : speed B z-speed B y = 2*π*((iteratedDeriv 2 B y-iteratedDeriv 2 B z)*Y B z +
      iteratedDeriv 2 B y*(Y B y-Y B z)) := by
    unfold speed
    rw [(dY h.smooth z).deriv,(dY h.smooth y).deriv]
    ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  refine (mul_le_mul (show 2*π ≤ 8 by linarith [pi_le_four]) (abs_add_le _ _)
    (abs_nonneg _) (by norm_num)).trans ?_
  rw [abs_mul,abs_mul (iteratedDeriv _ _ _),abs_sub_comm,abs_sub_comm (Y B y),
    abs_of_pos (show 0 < Y B z from exp_pos _)]
  apply (mul_le_mul_of_nonneg_left (add_le_add hb hd) (show (0:ℝ) ≤ 8 by norm_num)).trans_eq
  unfold modulus
  field_simp


end
end Sixteen
