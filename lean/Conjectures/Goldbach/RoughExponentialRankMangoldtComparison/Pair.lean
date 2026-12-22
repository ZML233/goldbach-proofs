import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Rank
import Conjectures.Goldbach.RoughExponentialRankMangoldtComparison.Tail

open Finset
open scoped Classical
noncomputable section
namespace QRank

def pair (N : ℕ) (B : ℕ → ℕ → ℝ) := ∑ j ∈ J N, ∑ k ∈ J N, (2:ℝ)^(j+k) * |B j k|

private theorem row_pos (N : ℕ) (F : ℕ → ℝ) : 0 ≤ row N F :=
  sum_nonneg fun _ _ => by positivity

private theorem pair_product (N : ℕ) (F G : ℕ → ℝ) :
    pair N (fun j k => F j * G k) = row N F * row N G := by
  unfold pair row
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  rw [pow_add, abs_mul]
  ring

private theorem pair_diff (N : ℕ) (F G A B : ℕ → ℝ) :
    pair N (fun j k => F j * G k - A j * B k) ≤
      row N (fun j => F j - A j) * row N G +
      row N A * row N (fun k => G k - B k) := by
  rw [← pair_product, ← pair_product]
  unfold pair
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only
  rw [show F j * G k - A j * B k = (F j - A j) * G k + A j * (G k - B k) by ring]
  exact abs_add_le _ _

private theorem range_good {N n : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) (hL : 3 ≤ L N)
    (hsmall : 200 * Real.log (L N) ≤ L N) {η : ℝ} (hη : 0 ≤ η)
    (hcut : (N:ℝ) ≤ (n:ℝ)*L N^3) :
    4 * L N ≤ 5 * Real.log n ∧
      (L N - Real.log n) / L N ≤ 3 * rate N η := by
  have hl : 0 < L N := by linarith
  have hN : 0 < N := by omega
  have ha : L N ≤ Real.log n + 3 * Real.log (L N) := by
    have hb := Real.log_le_log (by positivity) hcut
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hb
    norm_num at hb
    exact hb
  constructor
  · linarith
  · calc
      _ ≤ (3 * Real.log (L N)) / L N :=
        div_le_div_of_nonneg_right (by linarith) hl.le
      _ ≤ _ := by unfold rate; rw [mul_div_assoc]; linarith

theorem pairs : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ L N → 200 * Real.log (L N) ≤ L N →
    ∀ n ∈ I N, ∀ (η : ℝ) (f g : ℕ → ℝ → ℝ), 0 ≤ η → ok N f → ok N g →
      pair N (fun j k => R N f j n * R N g k (N-n)) ≤ C * W N n ∧
      pair N (fun j k => R N f j n * R N g k (N-n) -
        if good N η n then U f j n * U g k (N-n) else 0) ≤
          C * rate N η * W N n + (if good N η n then 0 else C * W N n) := by
  obtain ⟨C, hC, hr⟩ := rankRows
  refine ⟨6 * C^2, by positivity, ?_⟩
  intro N hL hs n hn η f g hη hf hg
  obtain ⟨hn2, hnN, hm2, hmN⟩ := mem_bounds hn
  obtain ⟨hfR, hfU⟩ := hr N n hn2 hnN f hf
  obtain ⟨hgR, hgU⟩ := hr N (N-n) hm2 hmN g hg
  have hn0 := (h_range N n).1
  have hm0 := (h_range N (N-n)).1
  have hw := (w_range N n).1
  have ht : 0 ≤ rate N η := add_nonneg hη
    (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  have hp : pair N (fun j k => R N f j n * R N g k (N-n)) ≤ 6 * C^2 * W N n := by
    rw [pair_product N (fun j => R N f j n) (fun k => R N g k (N-n))]
    calc
      _ ≤ C * H N n * (C * H N (N-n)) := mul_le_mul hfR hgR (row_pos _ _) (by positivity)
      _ = C^2 * W N n := by unfold W; ring
      _ ≤ 6 * C^2 * W N n :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)) hw
  refine ⟨hp, ?_⟩
  by_cases h : good N η n
  · simp only [h, ite_true, add_zero]
    obtain ⟨ha, hb, hsq, _⟩ := h
    obtain ⟨hna, hnb⟩ := range_good hn2 hnN hL hs hη ha
    obtain ⟨hma, hmb⟩ := range_good hm2 hmN hL hs hη hb
    obtain ⟨hU, hd⟩ := hfU (hsq.squarefree_of_dvd (dvd_mul_right _ _)) hna
    have he := (hgU (hsq.squarefree_of_dvd (dvd_mul_left _ _)) hma).2
    have hd' := hd.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnb hC.le) hn0)
    have he' := he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmb hC.le) hm0)
    refine (pair_diff N (fun j => R N f j n) (fun k => R N g k (N-n))
      (fun j => U f j n) (fun k => U g k (N-n))).trans ?_
    refine (add_le_add (mul_le_mul hd' hgR (row_pos _ _) (by positivity))
      (mul_le_mul hU he' (row_pos _ _) (by positivity))).trans ?_
    unfold W
    exact le_of_eq (by ring)
  · simp only [h, ite_false, sub_zero]
    exact hp.trans (le_add_of_nonneg_left (by positivity))

end QRank
