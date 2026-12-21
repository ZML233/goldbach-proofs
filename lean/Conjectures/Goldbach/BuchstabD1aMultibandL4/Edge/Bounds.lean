import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Identity
import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.Signs

noncomputable section
namespace L4Edge
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

variable {N n d f q z : ℕ} {m : ℝ}

theorem unit_abs (h : Level N m) (q : ℕ) : |unit N m q| ≤ 1 := by
  rw [unit]
  split
  next ht => exact abs_le.mpr ⟨by linarith [rate_le h ht.le],by linarith [rate_nn m (expo N q)]⟩
  simp

theorem shade_abs (h : Level N m) (q : ℕ) : |shade N m q| ≤ 1 := by
  rw [shade]
  split
  · simp
  exact unit_abs h _

theorem factor_abs (h : Level N m) (d : ℕ) : |factor N m d| ≤ 1 := by
  rw [factor,abs_mul,Finset.abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans ?_
  · exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => shade_abs h _)
  exact_mod_cast abs_moebius_le_one (n := d)

theorem front_abs (h : Level N m) (z d : ℕ) : |front N m z d| ≤ 1 := by
  rw [front,ar_eq]
  split_ifs <;> first | exact factor_abs h _ | simp

theorem ridge_abs (h : Level N m) (z d : ℕ) : |ridge N m z d| ≤ 1 := by
  rw [ridge,ar_eq]
  split_ifs <;> first | exact factor_abs h _ | simp

theorem far_abs (N : ℕ) (m : ℝ) (d : ℕ) : |far N m d| ≤ 1 := by
  rw [far,ar_eq]
  split_ifs <;> simp

theorem core_abs (h : Level N m) (hn : 0 < n) :
    |core N m n| ≤ (n.divisors.card:ℝ) := by
  rw [core_chosen h hn]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (s:=chosen N m n) (fun d _ => factor_abs h d)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))

theorem partner_abs (h : Level N m) (hn : 0 < n) :
    |partner N m n| ≤ (n.divisors.card:ℝ) := by
  rw [partner,ar_apply hn,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (core_abs h hn)
  rw [charge]
  split_ifs <;> norm_num

theorem partner_support (hn : partner N m n ≠ 0) : m ≤ expo N n ∧ Rough N m n := by
  rw [partner,ar_eq] at hn
  split at hn
  · contradiction
  constructor
  · by_contra ht
    rw [charge_small (lt_of_not_ge ht),mul_zero] at hn
    contradiction
  by_contra he
  rw [core,ite_eq_right he,zero_mul] at hn
  contradiction

theorem partner_short (h : Level N m) (hn : 0 < n) (hu : expo N n ≤ 0.55) :
    partner N m n = far N m n / 2 := by
  by_cases hp : n.Prime ∧ m ≤ expo N n
  · have hr : Rough N m n := by simpa [Rough,primeFac hp.1] using (floor_lt h).le.trans hp.2
    rw [partner,ar_apply hn,far,ar_apply hn,ite_eq_left hp,core,ite_eq_left hr,
        primeFac hp.1,sum_singleton,unit_high hp.2,charge_prime hp.1 hp.2]
    norm_num
  rw [far,ar_apply hn,ite_eq_right hp,zero_div]
  by_contra ht
  obtain ⟨ha,hb⟩ := partner_support ht
  have he := (expo_pos (by linarith [h.low]) ha).ne'
  have hz := hb _ ((Nat.minFac_prime he).mem_primeFactors (Nat.minFac_dvd n) hn.ne')
  have hv := Nat.minFac_sq_le_self hn (fun hpr => hp ⟨hpr,ha⟩)
  rw [sq] at hv
  have h₀ := Nat.minFac_pos n
  have hk := expo_mono N (Nat.mul_pos h₀ h₀) hv
  rw [expo_mul N h₀ h₀] at hk
  linarith [floor_gt h]

theorem ridge_support (hd : ridge N m z d ≠ 0) :
    0 < d ∧ Pass N m d ∧ Clean z d ∧ Cross N m d := by
  rw [ridge,ar_eq] at hd
  split at hd
  · contradiction
  next he =>
    split at hd
    next hh => exact ⟨Nat.pos_of_ne_zero he,hh⟩
    contradiction

theorem cross_range (hd : 0 < d) (hc : Cross N m d) :
    expo N d < 1 - m - delta := by
  have hp := Nat.minFac_pos d
  have hh := Nat.div_pos (Nat.minFac_le hd) hp
  have he := expo_mul N hp hh
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd d)] at he
  obtain ⟨_,hs,ht⟩ := hc
  unfold floorExp at hs
  linarith

theorem cross_composite (hd : Pass N m d) (hc : Cross N m d) : ¬ d.Prime :=
  fun hp => (hd.2 d hp.mem_primeFactors_self).not_ge hc.1

theorem after_clean (h : Level N m) (hd : ridge N m z d ≠ 0) (hf : After d.minFac f) :
    Clean z f := by
  obtain ⟨hp,_,hh,hc⟩ := ridge_support hd
  have h1 := (expo_pos (by linarith [h.low]) hc.1).ne'
  exact clean_of_after (hh _ ((Nat.minFac_prime h1).mem_primeFactors (Nat.minFac_dvd d) hp.ne')) hf

theorem cross_both (_h : Level N m) (hd : ridge N m z d ≠ 0) (hf : 0 < f)
    (hn : 1 - delta ≤ expo N (d*f)) : m ≤ expo N d ∧ m ≤ expo N f := by
  obtain ⟨hp,_,_,hc⟩ := ridge_support hd
  rw [expo_mul N hp hf] at hn
  exact ⟨hc.1,by linarith [cross_range hp hc]⟩

def label (H f : ℕ) := if f.Prime then H else f.minFac

theorem after_label (hd : 0 < d) (hc : Cross N m d) (h : Level N m)
    (hf : 1 < f) (ht : m ≤ expo N f) {H : ℕ} (hH : d ≤ H) :
    After d.minFac f ↔ d.minFac ≤ label H f := by
  by_cases hp : f.Prime
  · have hs : d.minFac ≤ f := by
      by_contra he
      have hu := expo_mono N hp.pos (le_of_not_ge he)
      linarith [hc.2.1,floor_lt h]
    simp [label,hp,After,hs,(Nat.minFac_le hd).trans hH]
  rw [label,ite_eq_right hp]
  refine ⟨fun ha => min_after ha (by omega) hf.ne',fun ha q hq => ha.trans ?_⟩
  exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq)

end L4Edge
end
