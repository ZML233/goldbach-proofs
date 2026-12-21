import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Envelope

noncomputable section
namespace L4Edge.Mass
open Filter Finset
open scoped Classical Topology

variable {N : ℕ} {m a b c e : ℝ}

theorem prime_upper (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, flag N 1 n) ≤ (1+e) * scale N := by
  filter_upwards [uniform he (by norm_num : (0:ℝ) < 1)] with N h
  have h1 := h 1 (by decide) (by simp [expo])
  exact (flags N 1).trans (by simpa using h1)

theorem semi_upper (hm : 1/3 < m) (hu : m ≤ 0.361) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, semi N m n) ≤
      ((1+e)/(1-m) * (4 * span m / (9 * pivot m)+e)) * scale N := by
  have hu' : m < 1 := by linarith
  filter_upwards [uniform he hu',weighted hm hu he,eventually_gt_atTop 1] with N hf hw hN
  have hpos := scale_pos hN
  have hu₁ := sub_pos.mpr hu'
  unfold semi
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ band N (pivot m) m,
        (1+e)/(1-m) * scale N * (rate m (expo N q)/(q:ℝ)) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,hpr,_,hx⟩ := mem_filter.mp hq
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left ((flags N q).trans (hf q hpr.pos hx.le))
        (show 0 ≤ rate m (expo N q) from le_max_left _ _)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hw
        (by positivity : 0 ≤ (1+e)/(1-m)*scale N)).trans_eq (by ring)

theorem pair_upper (ha : 0 < a) (hab : a < b) (hb : b ≤ m) (hc : 0 < c) (hcm : c < m)
    (hu : m ≤ 0.361) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, pairs N a b c m n) ≤
      ((1+e)/(1-2*m) * ((b-a)/a+e) * ((m-c)/c+e)) * scale N := by
  have hlt : 2*m < 1 := by linarith
  filter_upwards [uniform he hlt,recip ha hab (by linarith) he,
    recip hc hcm (by linarith) he,eventually_gt_atTop 1] with N hf hq hr hN
  have hn := scale_pos hN
  have h₂ := sub_pos.mpr hlt
  have h₃ := sub_pos.mpr hab
  unfold pairs
  rw [sum_comm]
  calc
    _ ≤ ∑ q ∈ band N a b, ∑ r ∈ band N c m,
        (1+e)/(1-2*m) * scale N * ((1/(q:ℝ)) * (1/(r:ℝ))) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨_,hpr,_,hx⟩ := mem_filter.mp hq
      rw [sum_comm]
      apply sum_le_sum
      intro r hr
      obtain ⟨_,hpr',_,hy⟩ := mem_filter.mp hr
      have hh : expo N (q*r) ≤ 2*m := by
        rw [expo_mul N hpr.pos hpr'.pos]
        linarith
      refine ((flags N _).trans (hf (q*r) (Nat.mul_pos hpr.pos hpr'.pos) hh)).trans_eq ?_
      rw [Nat.cast_mul,← mul_div_mul_comm,one_mul]
    _ ≤ _ := by
      simp only [← mul_sum, ← sum_mul]
      have ht := mul_le_mul hq hr (sum_nonneg (fun _ _ => by positivity)) (by positivity)
      exact (mul_le_mul_of_nonneg_left ht
        (by positivity : 0 ≤ (1+e)/(1-2*m)*scale N)).trans_eq (by ring)

theorem bad_upper (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, if n ∈ bad N then (5:ℝ) else 0) ≤ e * scale N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (1/e),L2c07.square_small,eventually_gt_atTop 1]
    with N hg hs hN
  change 1/e ≤ Real.log N at hg
  have hl := log_pos hN
  have hpos := scale_pos hN
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : ((range N).filter (· ∈ bad N)).card ≤ (L2c07.squareCost N).card :=
    (card_le_card (show (range N).filter (· ∈ bad N) ⊆ bad N from
      fun _ h => (mem_filter.mp h).2)).trans card_image_le
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hs)
    (by norm_num : (0:ℝ) ≤ 5)).trans ?_
  have hu : (1 / 200000000:ℝ) * 5 / Real.log N ≤ e := by
    rw [div_le_iff₀ hl]
    linarith only [(div_le_iff₀ he).mp hg]
  exact le_trans (le_of_eq (by unfold scale; ring))
    (mul_le_mul_of_nonneg_right hu hpos.le)

end L4Edge.Mass
end
