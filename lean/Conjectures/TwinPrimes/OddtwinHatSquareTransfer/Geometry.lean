import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

namespace Hat

set_option maxHeartbeats 800000 in
lemma geometry (i j : ℕ) (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (_h6 : 7200 - 2*(j+1) < 6*(7200 - 2*(i+1)))
    (_h3 : 2*(7200 - 2*(j+1)) < 3*j)
    (_h4 : 4*(7200 - 2*(j+1)) < 3*(7200-i-1))
    (m : ℕ) (hm : 0 < m) (ξ : ℝ) (hξ : 0 < ξ)
    (hA : ξ < ((7200 - 2*(j+1) : ℕ) : ℝ)/7200)
    (hAB : 5*ξ < (6*((7200 - 2*(i+1) : ℕ) : ℝ)-((7200 - 2*(j+1) : ℕ) : ℝ))/7200) :
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    0 < cutX ∧ 0 < cutY ∧ 0 < gap ∧
    cutX < (j:ℝ)/7200 ∧ cutX + 2*(((j:ℝ)+1)/7200) < 1 ∧
    cutY < (i:ℝ)/7200 ∧ cutY + 2*(((i:ℝ)+1)/7200) < 1 ∧
    (∀ r, 0 < height r ∧ height r < cutY) ∧
    (∀ r, 0 ≤ alpha r) ∧ (∑ r, alpha r) = 1 ∧
    (∀ r s, 0 < max (d r) (d s) ∧ max (d r) (d s) < (j:ℝ)/7200 ∧
      max (d r) (d s) + 2*(((j:ℝ)+1)/7200 + height r + height s) < 1) := by
  intro A B cutX cutY H gap height d alpha
  have hX : 0 < cutX := sub_pos.mpr hA
  have hXY : cutX < 6*cutY := by
    change 5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 at hAB
    dsimp only [cutX, cutY]
    linarith only [hAB]
  have hY : 0 < cutY := by linarith only [hXY, hX]
  have hXA : cutX + 2*(((j:ℝ)+1)/7200) < 1 := by
    dsimp only [cutX, A]
    rw [Nat.cast_sub (by omega : 2*(j+1) ≤ 7200)]
    push_cast
    linarith only [hξ]
  have hYB : cutY + 2*(((i:ℝ)+1)/7200) < 1 := by
    dsimp only [cutY, B]
    rw [Nat.cast_sub (by omega : 2*(i+1) ≤ 7200)]
    push_cast
    linarith only [hξ]
  have hj' : (2400:ℝ) ≤ j := by exact_mod_cast hj
  have hi' : (2400:ℝ) ≤ i := by exact_mod_cast hj.trans hji
  have hXj : cutX < (j:ℝ)/7200 := by linarith only [hj', hXA]
  have hYi : cutY < (i:ℝ)/7200 := by linarith only [hi', hYB]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hden : 0 < 2*(3+1/(m:ℝ)) := by positivity
  have hH : 0 < H := div_pos hX hden
  have hg : 0 < gap := div_pos hH hm'
  have heq : 6*H + 2*gap = cutX := by
    calc
      6*H + 2*gap = H * (2*(3+1/(m:ℝ))) := by dsimp only [gap]; ring
      _ = cutX := div_mul_cancel₀ _ hden.ne'
  have hheight (r : Fin m) : 0 < height r ∧ height r ≤ H := by
    have hr : (r.val:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt r.isLt
    constructor
    · exact mul_pos (by positivity) hg
    · calc
        height r ≤ (m:ℝ) * gap := mul_le_mul_of_nonneg_right hr hg.le
        _ = H := by rw [mul_comm]; exact div_mul_cancel₀ _ hm'.ne'
  have hd (r : Fin m) : 0 < d r ∧ d r < cutX := by
    dsimp only [d]
    constructor
    · linarith only [heq, hH, hg, (hheight r).2]
    · linarith only [hH, (hheight r).1]
  have hsum : 0 < ∑ t : Fin m, d t :=
    Finset.sum_pos (fun r _ => (hd r).1) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨hX, hY, hg, hXj, hXA, hYi, hYB, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨(hheight r).1, by linarith only [hXY, heq, hg, (hheight r).2]⟩
  · intro r
    exact (div_pos (hd r).1 hsum).le
  · dsimp only [alpha]
    rw [← Finset.sum_div, div_self hsum.ne']
  · intro r s
    refine ⟨lt_of_lt_of_le (hd r).1 (le_max_left _ _),
      (max_lt (hd r).2 (hd s).2).trans hXj, ?_⟩
    rcases le_total (d r) (d s) with hrs | hsr
    · rw [max_eq_right hrs]
      dsimp only [d]
      linarith only [hXA, (hheight r).2]
    · rw [max_eq_left hsr]
      dsimp only [d]
      linarith only [hXA, (hheight s).2]

end Hat
