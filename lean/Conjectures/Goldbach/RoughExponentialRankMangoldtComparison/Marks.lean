import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Cover
import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Growth
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

noncomputable section
open Finset Filter
open scoped Classical
namespace QRank

private theorem cutoff {N : ℕ} {η : ℝ} (h : largeN N) (he : 0 ≤ η) (ht : η ≤ 1/40) :
    3 ≤ ⌊Z N η⌋₊ ∧ Real.log (⌊Z N η⌋₊:ℕ) ≤ η * L N + 4 * Real.log (L N) ∧
    ∀ p ∈ smallP N η, (p:ℝ)^20 ≤ N := by
  have hl : 0 < L N := by linarith [h.2.1]
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by have := h.1; omega : 0 < N)
  have hz : 3 ≤ Z N η := le_trans (by norm_num : (3:ℝ) ≤ 3^4)
    ((pow_le_pow_left₀ (by norm_num) h.2.1 4).trans (le_max_left _ _))
  have hf : 3 ≤ ⌊Z N η⌋₊ := Nat.le_floor (by norm_num; exact hz)
  have ha : Real.log (Z N η) ≤ η * L N + 4 * Real.log (L N) := by
    unfold Z
    rcases le_total (L N ^ 4) ((N:ℝ)^η) with h' | h'
    · rw [max_eq_right h', Real.log_rpow hn]
      change η * L N ≤ _
      linarith [h.2.2.1]
    · rw [max_eq_left h', Real.log_pow]
      push_cast
      linarith [mul_nonneg he hl.le]
  refine ⟨hf,(Real.log_le_log ?_ (Nat.floor_le (by linarith : 0 ≤ Z N η))).trans ha,?_⟩
  · exact_mod_cast (by omega : 0 < ⌊Z N η⌋₊)
  intro p hp
  obtain ⟨hmem,hprime⟩ := mem_filter.mp hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
  have hb : (p:ℝ) ≤ Z N η := (Nat.cast_le.mpr (mem_Icc.mp hmem).2).trans
    (Nat.floor_le (by linarith))
  rw [← Real.log_le_log_iff (by positivity) hn, Real.log_pow]
  push_cast
  change 20 * Real.log p ≤ L N
  linarith [(Real.log_le_log hp0 hb).trans ha, h.2.2.2, mul_le_mul_of_nonneg_right ht hl.le]

theorem loss (C : ℝ) (hc : 0 < C) : ∃ D : ℝ, 0 < D ∧
    ∀ N : ℕ, largeN N → (∑ n ∈ I N, W N n) ≤ C * Y N →
    (∀ p : ℕ, p.Prime → (p:ℝ)^20 ≤ (N:ℝ) →
      (∑ n ∈ (I N).filter (fun n => p ∣ n * (N-n)), W N n) ≤
        C * (Real.log p / p) / L N * Y N) →
    ∀ η : ℝ, 0 ≤ η →
    (∑ n ∈ (I N).filter (fun n => ¬ good N η n), W N n) ≤ D * rate N η * Y N := by
  obtain ⟨_,_,M,hm,_,hb⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  refine ⟨10 + C * (M+40),by positivity,?_⟩
  intro N h hsum hmark η he
  have hl : 0 < L N := by linarith [h.2.1]
  have hy := y_pos h
  obtain ⟨her,hrr,hr⟩ := rate_ge h he
  by_cases ht : η ≤ 1/40
  · obtain ⟨hf,hz,hp⟩ := cutoff h he ht
    have hu : (∑ p ∈ smallP N η, Real.log p / (p:ℝ)) / L N ≤ (M+40)*rate N η := by
      have ha := (abs_le.mp (hb _ hf).1).2
      have heq : @Finset.filter ℕ Nat.Prime (fun p => Classical.propDecidable (Nat.Prime p))
          (Icc 2 ⌊Z N η⌋₊) = smallP N η := by ext; simp [smallP]
      rw [heq] at ha
      have hh : rate N η * L N = η * L N + Real.log (L N) := by
        unfold rate
        field_simp
      rw [div_le_iff₀ hl, mul_assoc]
      have hv : 1 ≤ rate N η * L N := (div_le_iff₀ hl).mp hrr
      linarith only [ha,hz,hh,mul_le_mul_of_nonneg_left hv hm.le,mul_nonneg he hl.le,h.2.2.1]
    have hs : (∑ p ∈ smallP N η, ∑ n ∈ (I N).filter (fun n => p ∣ n * (N-n)), W N n)
        ≤ C * ((M+40) * rate N η) * Y N := calc
      _ ≤ ∑ p ∈ smallP N η, C * (Real.log p / p) / L N * Y N :=
        sum_le_sum (fun p a => hmark p (mem_filter.mp a).2 (hp p a))
      _ = C * ((∑ p ∈ smallP N η, Real.log p / p) / L N) * Y N := by
        rw [← sum_mul, ← sum_div, ← mul_sum, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) hy.le
    exact (cover_w N η h.2.1).trans ((add_le_add (exc_w h he) hs).trans (le_of_eq (by ring)))
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => (w_range N n).1)) (hsum.trans ?_)
    apply mul_le_mul_of_nonneg_right _ hy.le
    have h40 : 1 ≤ 40 * rate N η := by linarith
    linarith only [mul_le_mul_of_nonneg_left h40 hc.le,hr,mul_nonneg (mul_nonneg hc.le hm.le) hr]

end QRank
