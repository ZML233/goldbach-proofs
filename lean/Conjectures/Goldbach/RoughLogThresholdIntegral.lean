import Mathlib

theorem Conjectures.Goldbach.RoughLogThresholdIntegral : (by
  classical
  exact ∀ (S : Finset ℕ) (q : ℕ → ℝ) (X l h : ℝ),
    1 < X → l ≤ h → (∀ i ∈ S, X ^ l ≤ q i ∧ q i ≤ X ^ h) →
    (∫ t in l..h, (((S.filter (fun i => X ^ t ≤ q i)).card : ℝ))) =
      ∑ i ∈ S, (Real.log (q i) / Real.log X - l)) := by
  classical
  intro S q X l h hX hlh hq
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have hqpos : ∀ i ∈ S, 0 < q i := fun i hi =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hX0 l) (hq i hi).1
  have key : ∀ i ∈ S, ∀ t : ℝ, (X ^ t ≤ q i ↔ t ≤ Real.log (q i) / Real.log X) := by
    intro i hi t
    rw [Real.rpow_def_of_pos hX0, ← Real.le_log_iff_exp_le (hqpos i hi), le_div_iff₀ hlogX, mul_comm]
  have hc : ∀ i ∈ S, l ≤ Real.log (q i) / Real.log X ∧ Real.log (q i) / Real.log X ≤ h := by
    intro i hi
    refine ⟨(key i hi l).1 (hq i hi).1, ?_⟩
    rw [div_le_iff₀ hlogX, ← Real.log_rpow hX0]
    exact Real.log_le_log (hqpos i hi) (hq i hi).2
  have hfun : ∀ t : ℝ, (((S.filter (fun i => X ^ t ≤ q i)).card : ℝ)) =
      ∑ i ∈ S, (if t ≤ Real.log (q i) / Real.log X then (1:ℝ) else 0) := by
    intro t
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : X ^ t ≤ q i
    · rw [if_pos hh, if_pos ((key i hi t).1 hh)]; norm_num
    · rw [if_neg hh, if_neg (fun h' => hh ((key i hi t).2 h'))]; norm_num
  have hanti : ∀ c : ℝ, Antitone (fun t : ℝ => if t ≤ c then (1:ℝ) else 0) := by
    intro c a b hab
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_refl _
    · exact absurd (le_trans hab h1) h2
    · norm_num
    · exact le_refl _
  have hint : ∀ c : ℝ, l ≤ c → c ≤ h →
      ∫ t in l..h, (if t ≤ c then (1:ℝ) else 0) = c - l := by
    intro c hlc hch
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hanti c).intervalIntegrable (a := l) (b := c))
      ((hanti c).intervalIntegrable (a := c) (b := h))]
    have h1 : ∫ t in l..c, (if t ≤ c then (1:ℝ) else 0) = ∫ t in l..c, (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le hlc] at hx
      rw [if_pos hx.2]
    have h2 : ∫ t in c..h, (if t ≤ c then (1:ℝ) else 0) = ∫ t in c..h, (0:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall (fun x hx => ?_)
      rw [Set.uIoc_of_le hch] at hx
      rw [if_neg (not_le.mpr hx.1)]
    rw [h1, h2]
    simp
  simp only [hfun]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hanti _).intervalIntegrable)]
  apply Finset.sum_congr rfl
  intro i hi
  exact hint _ (hc i hi).1 (hc i hi).2
