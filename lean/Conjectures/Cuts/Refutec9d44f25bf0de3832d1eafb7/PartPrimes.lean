import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxBase

noncomputable section
open Finset Filter
open scoped Classical

namespace Mx

private lemma count_primes_Ioc {m n : ℕ} (hmn : m ≤ n) :
    ((((Ioc m n).filter Nat.Prime).card : ℕ) : ℝ) =
      (n.primeCounting : ℝ) - m.primeCounting := by
  have he : (Ioc m n).filter Nat.Prime = n.primesLE \ m.primesLE := by
    ext p
    rw [mem_filter, mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
    grind
  rw [he, card_sdiff_of_subset (Nat.primesLE_mono hmn),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.cast_sub (Nat.monotone_primeCounting hmn)]

private lemma many_interval :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 20*m ≤ 9*n → n ≤ 4*m →
      (n : ℝ) ≤ 100 * Real.log m * ((Ioc m n).filter Nat.Prime).card := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1/100) (by norm_num))
  have hl := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (40 : ℝ))
  filter_upwards [eventually_ge_atTop 4, hu, hl] with m hm hupper hlog
  change 40 ≤ Real.log m at hlog
  rw [Nat.floor_natCast] at hupper
  intro n hmn hnm
  have hn : 4 ≤ n := by omega
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlogm : 0 < Real.log m := by linarith only [hlog]
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hfour : Real.log 4 ≤ 7/5 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9]
  have hratio : Real.log n ≤ 21/20 * Real.log m := by
    have h := Real.log_le_log (by positivity : 0 < (n : ℝ))
      (show (n : ℝ) ≤ 4 * (m : ℝ) by exact_mod_cast hnm)
    rw [Real.log_mul (by norm_num) hmpos.ne'] at h
    linarith only [h, hfour, hlog]
  have hu' := (le_div_iff₀ hlogm).mp hupper
  have hlo := (div_le_iff₀ hlogn).mp (Chebyshev.pi_ge_of_four_le hn)
  have hscale : 20 * (m : ℝ) ≤ 9 * (n : ℝ) := by exact_mod_cast hmn
  rw [count_primes_Ioc (by omega)]
  linarith only [hscale, hu', hlo, mul_le_mul_of_nonneg_right hfour hmpos.le,
    mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg n.primeCounting),
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    hmpos]

private lemma log_bound {Y m : ℕ} (hY : 1 ≤ Y) (hm : 0 < m) (hle : m ≤ Y^4800) :
    100 * Real.log m ≤ 10^8 * logN Y := by
  have h := Real.log_le_log (by exact_mod_cast hm : 0 < (m : ℝ))
    (show (m : ℝ) ≤ (Y : ℝ)^4800 by exact_mod_cast hle)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  have hnonneg := Real.log_nonneg (show 1 ≤ (Y : ℝ) by exact_mod_cast hY)
  unfold logN
  linarith only [h, hnonneg]

theorem many : ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^300 ≤ 10^8 * logN Y * (primesD Y).card ∧
 ∀ H : ℕ, Y ≤ H → H ≤ Y^4800 → (H:ℝ) ≤ 10^8 * logN Y * (pr H).card := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 many_interval
  filter_upwards [eventually_ge_atTop (4 * (M + 1))] with Y hY
  have hpos : 1 ≤ Y := by omega
  constructor
  · have hy := Nat.le_self_pow (show 300 ≠ 0 by decide) Y
    have hpow := Nat.pow_le_pow_right hpos (show 300 ≤ 4800 by decide)
    have hlow : M ≤ 9*Y^300/20 := by omega
    have hhigh : 9*Y^300/20 ≤ Y^4800 := by omega
    have h := hM _ hlow (Y^300) (by omega) (by omega)
    rw [Nat.cast_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (log_bound hpos (by omega) hhigh) (Nat.cast_nonneg _))
  · intro H hYH hH
    have h := hM H (by omega) (4*H) (by omega) le_rfl
    have hle : (H : ℝ) ≤ ((4*H : ℕ) : ℝ) := by
      exact_mod_cast (show H ≤ 4*H by omega)
    exact hle.trans (h.trans (mul_le_mul_of_nonneg_right
      (log_bound hpos (by omega) hH) (Nat.cast_nonneg _)))

end Mx
