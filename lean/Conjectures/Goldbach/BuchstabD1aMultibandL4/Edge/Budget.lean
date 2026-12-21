import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Upper

noncomputable section
namespace L4Edge
open Filter Finset Mass
open scoped Classical Topology

variable {m : ℝ}

theorem extra_nn (hm : 1/3 < m) (hu : m ≤ 0.361) : 0 ≤ extra m := by
  obtain ⟨h₁,h₂,h₃⟩ := Mass.order hm
  have ha : 0 < floorExp m := by linarith [floor_pos hu]
  have hb := ha.trans h₁
  have hc := hb.trans h₂
  have ht := span_pos hm
  have hs : 0 < 1 - m := by linarith
  have hr : 0 < 1 - 2*m := by linarith
  have h₄ := sub_pos.mpr h₁
  have h₅ := sub_pos.mpr h₃
  have h₆ := sub_pos.mpr (h₂.trans h₃)
  unfold extra delta
  positivity

private def inflated (m t : ℝ) : ℝ :=
  (1+t) + (1+t)/(1-m) * (4*span m/(9*pivot m)+t) +
    (2/3) * ((1+t)/(1-2*m) * ((pivot m-floorExp m)/floorExp m+t) *
      ((m-upperThird m)/upperThird m+t)) +
    (2*delta/span m) * ((1+t)/(1-2*m) * ((m-pivot m)/pivot m+t) *
      ((m-pivot m)/pivot m+t)) + t

private theorem close {e : ℝ} (he : 0 < e) (m : ℝ) :
    ∃ t : ℝ, 0 < t ∧ inflated m t ≤ 1 + extra m + e := by
  have eq : inflated m 0 = 1 + extra m := by unfold inflated extra; ring
  have hc : Continuous (inflated m) := by unfold inflated; fun_prop
  have ht : Tendsto (inflated m) (𝓝[>] 0) (𝓝 (1 + extra m)) := by
    rw [← eq]
    exact hc.continuousWithinAt
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually_le_const (lt_add_of_pos_right _ he))).exists

theorem budget (hm : 1/3 < m) (hu : m ≤ 0.361) : Budget m (extra m) := by
  intro e he
  obtain ⟨t,ht,ht'⟩ := close he m
  obtain ⟨h₁,h₂,h₃⟩ := Mass.order hm
  have ha : 0 < floorExp m := by linarith [floor_pos hu]
  have hb := ha.trans h₁
  have hc := hb.trans h₂
  have h₄ := h₂.trans h₃
  have hd : 0 ≤ 2*delta/span m := div_nonneg (by norm_num [delta]) (span_pos hm).le
  filter_upwards [prime_upper ht,semi_upper hm hu ht,
    pair_upper ha h₁ h₄.le hc h₃ hu ht,pair_upper hb h₄ le_rfl hb h₄ hu ht,
    bad_upper ht,eventually_gt_atTop 1] with N h₀ h₁' h₂' h₃' hbad hN W hW
  refine (sum_le_sum (fun n hn => cover hN hm hu (mem_range.mp hn) (hW n hn))).trans ?_
  simp only [envelope,sum_add_distrib,← mul_sum]
  have h := add_le_add (add_le_add (add_le_add (add_le_add h₀ h₁')
    (mul_le_mul_of_nonneg_left h₂' (by norm_num : (0:ℝ) ≤ 2/3)))
      (mul_le_mul_of_nonneg_left h₃' hd)) hbad
  refine h.trans ?_
  rw [mul_div_assoc (1 + extra m + e) (N:ℝ) (Real.log N)]
  change _ ≤ (1 + extra m + e) * Mass.scale N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht' (scale_pos hN).le)
  exact le_of_eq (by simp only [inflated,add_mul,mul_assoc])

end L4Edge
end
