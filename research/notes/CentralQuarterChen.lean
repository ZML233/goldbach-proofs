import CentralQuarterPrimePowerRemoval
import Conjectures.Goldbach.ChenG3SwitchedUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CentralQuarterChen
open Finset

theorem central_coprime {n p r q : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (h4 : 4 ≤ r) (hlt : r < q) (hwin : n ≤ 4*p)
    (hpn : p ≤ n) (he : n-p = r*q) : Nat.Coprime (r*q) n := by
  have hsum : n = p + r*q := by omega
  have hcop : Nat.Coprime p (r*q) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp hd with h | h
    · have heq := (Nat.dvd_prime hr).mp h
      rcases heq with h | h
      · exact hp.ne_one h
      · subst r
        nlinarith [Nat.mul_le_mul_left p (show 4 ≤ q by omega), hp.pos]
    · rcases (Nat.dvd_prime hq).mp h with h | h
      · exact hp.ne_one h
      · subst q
        nlinarith [Nat.mul_le_mul_right p h4, hp.pos]
  rw [hsum]
  simpa using hcop.symm

theorem chen_coefficient :
    8 * Real.log ((1 - (0.499 : ℝ)) / 0.499) + 0.001 < 0.034 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 - (0.499 : ℝ)) / 0.499 by norm_num)
  linarith

end CentralQuarterChen

namespace CentralQuarterChen
open Finset

open scoped Classical

/-- Transfer the switched upper estimate to the closed central quarter window. -/
theorem central_distinct_bound (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (h : (((Ico (2 : ℕ) n).filter fun (p : ℕ) => p.Prime ∧ (p : ℝ) < (1 - (0.05 : ℝ)) * n ∧
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ r < q ∧ (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧
        Nat.Coprime (r*q) n ∧ n-p = r*q).card : ℝ) ≤
      (8 * Real.log ((1 - (0.499 : ℝ)) / 0.499) + 0.001) * T) :
    (((range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r < q ∧
        (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q).card : ℝ) ≤ 0.034*T := by
  classical
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right chen_coefficient.le hT))
  exact_mod_cast Finset.card_le_card (by
    intro p hp
    obtain ⟨_, hprime, hlo, hhi, r, q, hr, hq, h4, hlt, hz, he⟩ := mem_filter.mp hp
    have hp2 := hprime.two_le
    have hpn : p < n := by omega
    have hc := central_coprime hprime hr hq h4 hlt hlo hpn.le he
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨hp2,hpn⟩, hprime, ?_, r,q,hr,hq,hlt,hz,hc,he⟩
    have hh : (4:ℝ)*p ≤ 3*n := by exact_mod_cast hhi
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    linarith)
end CentralQuarterChen

namespace CentralQuarterChen
open Finset
open scoped Classical

noncomputable def chenMain (n : ℕ) : ℝ :=
  ((∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1 : ℝ)-1)^2 else 1) *
    ∏ p ∈ n.primeFactors.filter (2 < ·), (((p : ℝ)-1)/((p : ℝ)-2))) *
    n / (Real.log n)^2

theorem eventual_central_distinct :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
    (((range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧
      ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r < q ∧
        (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q).card : ℝ) ≤ 0.034*chenMain n := by
  obtain ⟨N, h⟩ := Conjectures.Goldbach.ChenG3SwitchedUpper 0.499 0.05 0.001
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨N, fun n hn he => ?_⟩
  have hh := h n hn he
  apply central_distinct_bound n
  rotate_left
  · convert! hh using 1 <;> first | rfl | (apply congrArg (fun s : Finset ℕ => (s.card : ℝ)); ext p; simp) | (unfold chenMain; congr 5 <;> ext p <;> simp)
  have hp : 0 < 8 * Real.log ((1 - (0.499:ℝ))/0.499) + 0.001 := by
    have := Real.log_pos (show 1 < (1 - (0.499:ℝ))/0.499 by norm_num)
    linarith
  by_contra! hneg
  have hm : 0 ≤ (8 * Real.log ((1 - (0.499:ℝ))/0.499) + 0.001) * chenMain n := by
    convert! (Nat.cast_nonneg _).trans hh using 1 <;> first | rfl | (unfold chenMain; congr 5 <;> ext p <;> simp)
  exact (not_lt_of_ge hm) (mul_neg_of_pos_of_neg hp hneg)
end CentralQuarterChen

namespace CentralQuarterChen
open Finset
open scoped Classical

theorem eventual_semiprime_budget
    (hsq : ∃ N : ℕ, ∀ n ≥ N,
      ((((range (n+1)).filter fun p => n ≤ 4*p ∧ 4*p ≤ 3*n).filter
        fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ n-p = r^2).card : ℝ) ≤ 0.006 * chenMain n) :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      (((range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r ≤ q ∧
        (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q).card : ℝ) ≤ 0.04 * chenMain n := by
  obtain ⟨A,hA⟩ := eventual_central_distinct
  obtain ⟨B,hB⟩ := hsq
  refine ⟨max A B, fun n hn he => ?_⟩
  have hd := hA n ((le_max_left ..).trans hn) he
  have hs := hB n ((le_max_right ..).trans hn)
  let D := (range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r < q ∧ (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q
  change (D.card : ℝ) ≤ _ at hd
  let S := (((range (n+1)).filter fun p => n ≤ 4*p ∧ 4*p ≤ 3*n).filter fun p => p.Prime ∧ ∃ r : ℕ, r.Prime ∧ n-p = r^2)
  change (S.card : ℝ) ≤ _ at hs
  refine le_trans ?_ (show (D.card : ℝ) + S.card ≤ _ by linarith)
  exact_mod_cast (Finset.card_le_card (s := (range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧ ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r ≤ q ∧ (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q) (t := D ∪ S) (by
    intro p hp
    obtain ⟨hw,hp,hl,hu,r,q,hr,hq,h4,hord,hz,heq⟩ := mem_filter.mp hp
    rcases lt_or_eq_of_le hord with hlt | rfl
    · apply mem_union_left
      dsimp only [D]
      exact mem_filter.mpr ⟨hw,hp,hl,hu,r,q,hr,hq,h4,hlt,hz,heq⟩
    · apply mem_union_right
      dsimp only [S]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,hl,hu⟩, hp,r,hr,by simpa [pow_two] using heq⟩
    )).trans (Finset.card_union_le D S)
end CentralQuarterChen

namespace CentralQuarterChen
open Finset Filter CentralQuarterPrimePowerRemoval
open scoped Classical

theorem chenMain_eq_predicted (n : ℕ) : chenMain n = predicted n := by
  unfold chenMain predicted
  rw [prime_product_eq]

theorem eventual_semiprime_loss :
    ∃ N : ℕ, ∀ n ≥ N, Even n →
      (((range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r ≤ q ∧
        (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q).card : ℝ) ≤ 0.04 * predicted n := by
  simp_rw [← chenMain_eq_predicted]
  apply eventual_semiprime_budget
  simpa only [chenMain_eq_predicted, window] using eventually_atTop.mp eventual_prime_square_loss
end CentralQuarterChen

namespace CentralQuarterChen
open Finset Filter CentralQuarterPrimePowerRemoval
open scoped Classical

private theorem rough_composite_split {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hcube : m < m.minFac ^ 3) :
    ∃ q : ℕ, q.Prime ∧ m.minFac ≤ q ∧ m = m.minFac * q := by
  obtain ⟨q, he⟩ := Nat.minFac_dvd m
  have hr := Nat.minFac_prime (show m ≠ 1 by omega)
  have hq : 1 < q := by
    by_contra! h
    interval_cases q
    · simpa using (show 1 < m.minFac * 0 from he ▸ hm)
    · exact hc ((by simpa only [Nat.mul_one] using he : m = m.minFac).symm ▸ hr)
  have hd : q ∣ m := ⟨m.minFac, by rw [mul_comm]; exact he⟩
  refine ⟨q, ?_, Nat.minFac_le_of_dvd hq hd, he⟩
  by_contra h
  have ha := Nat.minFac_le_of_dvd (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd q).trans hd)
  have hb := Nat.minFac_sq_le_self (show 0 < q by omega) h
  have hsq : m.minFac ^ 2 ≤ q := (Nat.pow_le_pow_left ha 2).trans hb
  have hmul := Nat.mul_le_mul_left m.minFac hsq
  nlinarith

noncomputable def roughCandidates (n : ℕ) := (window n).filter fun p =>
  p.Prime ∧ (n : ℝ) ^ (0.499 : ℝ) ≤ ((n-p).minFac : ℝ)

theorem cut_of_rough_candidates
    (h : ∀ᶠ n : ℕ in atTop, Even n → 6 ∣ n →
      0.94 * predicted n ≤ ((roughCandidates n).card : ℝ)) :
    ∀ᶠ n : ℕ in atTop, Even n → 6 ∣ n →
      0.90 * predicted n ≤ ((primePairs n).card : ℝ) := by
  obtain ⟨N,hN⟩ := eventual_semiprime_loss
  filter_upwards [h, eventually_ge_atTop N, eventually_ge_atTop 256] with n hh hn hbig
  intro he h6
  specialize hh he h6
  have loss := hN n hn he
  let B := (range (n+1)).filter fun p => p.Prime ∧ n ≤ 4*p ∧ 4*p ≤ 3*n ∧
        ∃ r q : ℕ, r.Prime ∧ q.Prime ∧ 4 ≤ r ∧ r ≤ q ∧
        (n : ℝ) ^ (0.499 : ℝ) ≤ r ∧ n-p = r*q
  change (B.card : ℝ) ≤ _ at loss
  have cov : roughCandidates n ⊆ primePairs n ∪ B := by
    intro p hp
    obtain ⟨hw,hp,hz⟩ := mem_filter.mp hp
    by_cases hc : (n-p).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hp,hc⟩)
    obtain ⟨hran,hlo,hhi⟩ := mem_filter.mp hw
    have hnr : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpow : (n:ℝ) < ((n:ℝ)^ (0.499:ℝ))^3 := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      simpa using Real.rpow_lt_rpow_of_exponent_lt hnr (by norm_num : (1:ℝ) < 0.499 * (3:ℕ))
    have hhpow := hpow.trans_le (pow_le_pow_left₀ (by positivity) hz 3)
    have hcube : n < (n-p).minFac ^ 3 := by exact_mod_cast hhpow
    have h4 : 4 ≤ (n-p).minFac := by
      by_contra! hsmall
      have ht := Nat.pow_le_pow_left (show (n-p).minFac ≤ 3 by omega) 3
      omega
    obtain ⟨q,hq,horder,hm⟩ := rough_composite_split (show 1 < n-p by omega) hc
      (lt_of_le_of_lt (Nat.sub_le ..) hcube)
    exact mem_union_right _ (mem_filter.mpr ⟨hran,hp,hlo,hhi,_,q,
      Nat.minFac_prime (by omega),hq,h4,horder,hz,hm⟩)
  have hb : ((roughCandidates n).card : ℝ) ≤ (primePairs n).card + B.card := by
    exact_mod_cast (card_le_card cov).trans (card_union_le ..)
  linarith
end CentralQuarterChen
