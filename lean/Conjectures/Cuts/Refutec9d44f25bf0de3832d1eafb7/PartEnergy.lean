import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxEstimates

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private theorem prSubset (m : ℕ) : pr m ⊆ Ioc m (4*m) :=
  filter_subset _ _

private theorem prCardBound (m : ℕ) : ((pr m).card : ℝ) ≤ 4 * (m : ℝ) := by
  have h := card_le_card (prSubset m)
  rw [Nat.card_Ioc] at h
  exact_mod_cast h.trans (Nat.sub_le _ _)

private theorem rightEBound {Y A B P Q : ℕ} (s : Scale Y A B P Q) (t : ℝ) :
    rightE B Q t ≤ (Y : ℝ)^6404 := by
  have hy : (4 : ℝ) ≤ Y := by
    exact_mod_cast (show 4 ≤ Y from le_trans (by decide) s.big)
  have hy1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hy
  have hB : ((pr B).card : ℝ) ≤ (Y : ℝ)^1600 := by
    calc
      _ ≤ 4 * (B : ℝ) := prCardBound B
      _ ≤ (Y : ℝ) * (Y : ℝ)^1599 :=
        mul_le_mul hy (by exact_mod_cast s.bh) (by positivity) (by positivity)
      _ = _ := (pow_succ' (Y : ℝ) 1599).symm
  have hQ : ((pr Q).card : ℝ) ≤ (Y : ℝ)^3203 := by
    calc
      _ ≤ 4 * (Q : ℝ) := prCardBound Q
      _ ≤ (Y : ℝ) * (Y : ℝ)^3202 :=
        mul_le_mul hy (by exact_mod_cast s.qh) (by positivity) (by positivity)
      _ = _ := (pow_succ' (Y : ℝ) 3202).symm
  have hs (v : ℝ) : ‖series (pr B) (fun _ => 1) v‖ ≤ (Y : ℝ)^1600 := by
    unfold series
    refine (norm_sum_le _ _).trans ?_
    simpa [ph, Complex.norm_exp] using hB
  unfold rightE spec
  calc
    _ ≤ ∑ _q ∈ pr Q, ((Y : ℝ)^1600)^2 := by
      exact sum_le_sum fun q _ => pow_le_pow_left₀ (norm_nonneg _) (hs (q*t)) 2
    _ = ((pr Q).card : ℝ) * ((Y : ℝ)^1600)^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Y : ℝ)^3203 * ((Y : ℝ)^1600)^2 :=
      mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
    _ = (Y : ℝ)^6403 := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hy1 (by decide)

private theorem energyBound {Y : ℕ} (hy : 10^10 ≤ Y) (hb : majorCardGoal)
    (f : ℝ → ℂ) (g : ℝ → ℝ) {d : ℝ}
    (heq : ((Y^4801 : ℕ) : ℝ) * d =
      ∑ r ∈ range (Y^4801), ‖f (freq (Y^4801) r)‖^2 * g (freq (Y^4801) r))
    (hs : (∑ r ∈ range (Y^4801), ‖f (freq (Y^4801) r)‖^2) ≤
      ((Y^4801 : ℕ) : ℝ) * (Y : ℝ)^4801)
    (hp : ∀ t, ‖f t‖^2 * g t ≤ ‖f t‖^2 * (Y : ℝ)^6185 +
      if major Y t then (Y : ℝ)^14786 else 0) :
    d ≤ (Y : ℝ)^10988 := by
  have hy2 : (2 : ℝ) ≤ Y := by
    exact_mod_cast (show 2 ≤ Y from le_trans (by decide) hy)
  have hy1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) hy2
  have hy0 : 0 < Y := lt_of_lt_of_le (by decide) hy
  let N := Y^4801
  have hn : (N : ℝ) = (Y : ℝ)^4801 := Nat.cast_pow _ _
  have hpos : (0 : ℝ) < N := by
    unfold N
    positivity
  have hc : (((range N).filter fun r => major Y (freq N r)).card : ℝ) ≤
      (Y : ℝ)^910 := by
    exact_mod_cast hb hy
  have hmain : (∑ r ∈ range N, ‖f (freq N r)‖^2 * (Y : ℝ)^6185) ≤
      (Y : ℝ)^15787 := by
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (Y : ℝ)^6185)).trans_eq ?_
    rw [show ((Y^4801 : ℕ) : ℝ) = (Y : ℝ)^4801 from hn, ← pow_add, ← pow_add]
  have hmajor : (∑ r ∈ range N, if major Y (freq N r) then (Y : ℝ)^14786 else 0) ≤
      (Y : ℝ)^15787 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (Y : ℝ)^14786)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hy1 (by decide)
  refine le_of_mul_le_mul_left ?_ hpos
  calc
    (N : ℝ) * d = ∑ r ∈ range N, ‖f (freq N r)‖^2 * g (freq N r) := heq
    _ ≤ ∑ r ∈ range N, (‖f (freq N r)‖^2 * (Y : ℝ)^6185 +
        if major Y (freq N r) then (Y : ℝ)^14786 else 0) :=
      sum_le_sum fun r _ => hp (freq N r)
    _ ≤ (Y : ℝ)^15787 + (Y : ℝ)^15787 := by
      rw [sum_add_distrib]
      exact add_le_add hmain hmajor
    _ = 2 * (Y : ℝ)^15787 := (two_mul _).symm
    _ ≤ (Y : ℝ) * (Y : ℝ)^15787 := mul_le_mul_of_nonneg_right hy2 (by positivity)
    _ ≤ (N : ℝ) * (Y : ℝ)^10988 := by
      rw [hn, ← pow_succ', ← pow_add]
      exact pow_le_pow_right₀ hy1 (by decide)

theorem energy (hparse : parseGoal) (hb : majorCardGoal) (he : parseBoxGoal) (hu : parseUniqGoal)
 (hmi : ∀ {Y H J : ℕ} (s : Hsmall Y H J) {t : ℝ} (hm : ¬ major Y t) {S U : Finset ℕ} (hs : S ⊆ Ioc H (4*H)) (hu : U ⊆ Ioc J (4*J)) {z : ℕ → ℝ} (hz : ∀ a ∈ S, |z a| ≤ 10), spec S U z t ≤ (Y:ℝ)^6185) (hma : ∀ {Y A B P Q : ℕ} (s : Scale Y A B P Q) {t : ℝ} (hm : major Y t), leftE Y A P t ≤ (Y:ℝ)^6185 ∧ ‖u Y A P t‖ ≤ (Y:ℝ)^4191)
 {Y A B P Q : ℕ} (s : Scale Y A B P Q) (hx : ∀ a ∈ Ioc A (4*A), |x Y a| ≤ 10) :
 sdev (box A B P Q) row (weight Y) ≤ (Y:ℝ)^10988 ∧ sdev (box A B P Q) col (weight Y) ≤ (Y:ℝ)^10988 := by
  have hy : 1 ≤ Y := le_trans (by decide) s.big
  have hap : Hsmall Y A P :=
    ⟨s.big, s.al, s.ah.trans (pow_le_pow_right₀ hy (by decide)),
      (pow_le_pow_right₀ hy (by decide)).trans s.pl, s.ph, s.ap⟩
  have hbq : Hsmall Y B Q :=
    ⟨s.big, (pow_le_pow_right₀ hy (by decide)).trans s.bl, s.bh,
      s.ql, s.qh.trans (pow_le_pow_right₀ hy (by decide)), s.bq⟩
  obtain ⟨hr, hc⟩ := he hparse s
  obtain ⟨hv, hw⟩ := hu hparse s hx
  constructor
  · refine energyBound s.big hb (vq B Q) (leftE Y A P) hr hv ?_
    intro t
    have hl : leftE Y A P t ≤ (Y : ℝ)^6185 := by
      by_cases hm : major Y t
      · exact (hma s hm).1
      · exact hmi hap hm (Subset.refl _) (prSubset P) hx
    refine (mul_le_mul_of_nonneg_left hl (sq_nonneg _)).trans ?_
    exact le_add_of_nonneg_right (by split <;> positivity)
  · refine energyBound s.big hb (u Y A P) (rightE B Q) hc hw ?_
    intro t
    by_cases hm : major Y t
    · rw [ite_eq_left hm]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      calc
        _ ≤ ‖u Y A P t‖^2 * (Y : ℝ)^6404 :=
          mul_le_mul_of_nonneg_left (rightEBound s t) (sq_nonneg _)
        _ ≤ ((Y : ℝ)^4191)^2 * (Y : ℝ)^6404 :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hma s hm).2 2) (by positivity)
        _ = (Y : ℝ)^14786 := by rw [← pow_mul, ← pow_add]
    · rw [ite_eq_right hm, add_zero]
      have hright : rightE B Q t ≤ (Y : ℝ)^6185 :=
        hmi hbq hm (prSubset B) (prSubset Q) (z := fun _ => 1) (by intros; norm_num)
      exact mul_le_mul_of_nonneg_left hright (sq_nonneg _)

end Mx
