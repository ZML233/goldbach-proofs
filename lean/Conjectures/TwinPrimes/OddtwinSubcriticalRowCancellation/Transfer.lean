import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Piece
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel

namespace SubCompress
open Hat SubRectSelected Finset
open scoped Classical
noncomputable section

private def bandMark (c : ℝ) (I : Set ℝ) : Hat.Mark :=
  fun n {_} [_] deg S =>
    let t := ∑ j ∈ S, (deg j : ℝ) / n
    if t ∈ I then w c t else 0

private lemma band_valid (c : ℝ) (I : Set ℝ) (hi : Inside I) :
    Valid (6/25) (42/100) (bandMark c I) := by
  constructor
  · intro n ι η _ _ f deg S hf
    simp only [bandMark, Function.comp_apply, sum_image hf.injOn]
  · intro n ι _ deg S h
    dsimp only [bandMark] at h
    split at h
    next ht => exact hi _ ht
    next => exact (h rfl).elim

private lemma band_eq (c : ℝ) (I : Set ℝ) (n : ℕ) :
    B c I n = Hat.Z (bandMark c I) n := by
  funext m
  unfold Hat.Z B raw
  refine sum_congr rfl fun S _ => ?_
  simp only [bandMark, mass, ite_mul, zero_mul]
  exact if_congr Iff.rfl rfl rfl

private lemma band_bound (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I) :
    ∀ t ∈ I, |w c t| ≤ 1 := by
  intro t ht
  obtain ⟨hl, hu⟩ := hi t ht
  exact w_bound c hc t ⟨(by norm_num : (0 : ℝ) ≤ 6/25).trans hl, hu.trans (by norm_num)⟩

private lemma emp_left_sub {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h (fun x => f x - g x) t =
      emp κ n s h f t - emp κ n s h g t := by
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_sub_ite, sub_self, sub_mul]

private lemma emp_right_sub {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h f (fun x => g x - t x) =
      emp κ n s h f g - emp κ n s h f t := by
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_sub_ite, sub_self, mul_sub]

private lemma first_error (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J) :
    Vanish (F := F) (fun κ n s h => emp κ n s h
      (fun m => B c I n m - SubCompress.piece c I n m) (B c J n)) := by
  simp_rw [band_eq c J]
  refine Hat.peel F h2 (1/10) (6/25) (42/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n m => B c I n m - SubCompress.piece c I n m) (bandMark c J)
    (band_valid c J hj) ?_ ?_
  · intro n m hm
    exact sub_eq_zero.mpr (piece_eq_of_min c I n m hm).symm
  · refine Or.inr ⟨?_, ?_⟩
    · intro n m
      have ha : |B c I n m| ≤ (2 : ℝ)^m.card :=
        raw_bound I (w c) (band_bound c hc I hi) n m
      have hpow : (2 : ℝ)^m.card ≤ (8 : ℝ)^m.card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      refine (abs_sub _ _).trans ?_
      linarith only [ha, hpow, abs_nonneg (B c I n m), piece_bound c hc I hi n m]
    · intro n ι _ deg S
      dsimp only [bandMark]
      split
      next ht => exact band_bound c hc J hj _ ht
      next => norm_num

private lemma second_error (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J) :
    Vanish (F := F) (fun κ n s h => emp κ n s h
      (fun m => B c J n m - cut c J n m) (SubCompress.piece c I n)) := by
  rw [SubCompress.piece_eq]
  refine Hat.peel F h2 (1/10) (6/25) (44/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun n m => B c J n m - cut c J n m) (coeff c I) (coeff_valid c I hi) ?_ ?_
  · intro n m hm
    exact sub_eq_zero.mpr (ite_eq_left hm).symm
  · refine Or.inl ⟨?_, @coeff_bound c hc I hi, SubCompress.clipped_bound c hc I hi⟩
    intro n m
    dsimp only [cut]
    split
    · rw [sub_self, abs_zero]
      positivity
    · rw [sub_zero]
      exact (raw_bound J (w c) (band_bound c hc J hj) n m).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))

lemma transfer (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (B c I n) (B c J n) -
      emp κ n s h (SubCompress.piece c I n) (cut c J n)) := by
  have h₁ := first_error F h2 c hc I J hi hj
  have h₂ := van_flip F h2 (fun n m => B c J n m - cut c J n m) (SubCompress.piece c I)
    (second_error F h2 c hc I J hi hj)
  simp_rw [emp_left_sub] at h₁
  simp_rw [emp_right_sub] at h₂
  simpa only [sub_add_sub_cancel] using van_add h₁ h₂

lemma transfer_flip (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J) :
    Vanish (F := F) (fun κ n s h => emp κ n s h (B c J n) (B c I n) -
      emp κ n s h (cut c J n) (SubCompress.piece c I n)) := by
  have h₁ := van_flip F h2 (fun n m => B c I n m - SubCompress.piece c I n m) (B c J)
    (first_error F h2 c hc I J hi hj)
  have h₂ := second_error F h2 c hc I J hi hj
  simp_rw [emp_right_sub] at h₁
  simp_rw [emp_left_sub] at h₂
  simpa only [sub_add_sub_cancel] using van_add h₁ h₂

end
end SubCompress
