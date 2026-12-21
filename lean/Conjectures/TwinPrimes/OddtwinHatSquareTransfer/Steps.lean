import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Group
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Simple
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Zero
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

namespace Hat
open Finset
open scoped Classical
noncomputable section

def keep (d : ℝ) (f : ℕ → Multiset ℕ → ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if ∀ x ∈ m, d ≤ (x:ℝ)/n then f n m else 0

private lemma plain_eight (i a : ℕ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |plain i a cut n m| ≤ (8:ℝ)^m.card :=
  (plain_bound i a cut n m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

private lemma piece_eight (j b : ℕ) (cut h k gap : ℝ) (hg : 0 < gap)
    (n : ℕ) (m : Multiset ℕ) :
    |piece j b cut h k gap n m| ≤ (8:ℝ)^m.card := by
  rw [piece_eq j b cut h k gap hg, ← Z_clip_eq _ ((8:ℝ)^m.card) n m le_rfl]
  exact clipped_bound j b cut h k gap hg _ n m

private lemma emp_sub {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h (fun x => f x - g x) t =
      emp κ n s h f t - emp κ n s h g t := by
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_sub_ite, sub_self, sub_mul]

private lemma emp_sub_right {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
    emp κ n s h f (fun x => g x - t x) =
      emp κ n s h f g - emp κ n s h f t := by
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_sub_ite, sub_self, mul_sub]

variable (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
include h2

private lemma peel_plain (i j a b : ℕ) (cut d : ℝ) (hd : 0 < d)
    (hl : d < (j:ℝ)/7200) (he : d + 2*(((j:ℝ)+1)/7200) < 1)
    (f : ℕ → Multiset ℕ → ℝ)
    (hf : ∀ (n : ℕ) (m : Multiset ℕ), (∀ x ∈ m, d ≤ (x:ℝ)/n) → plain i a 0 n m = f n m)
    (hb : ∀ n m, |f n m| ≤ (8:ℝ)^m.card) :
    Vanish (F:=F) (fun κ n s h =>
      emp κ n s h (fun x => plain i a 0 n x - f n x) (plain j b cut n)) := by
  simp_rw [simple_eq j b cut]
  refine peel F h2 d _ _ hd hl (by linarith) he (fun n x => plain i a 0 n x - f n x)
    (simple j b cut) (simple_valid j b cut) (fun n m hm => sub_eq_zero.mpr (hf n m hm)) ?_
  refine Or.inr ⟨?_, @simple_bound j b cut⟩
  intro n m
  have hpos : 0 ≤ (8:ℝ)^m.card := by positivity
  refine (abs_sub _ _).trans ?_
  linarith only [plain_eight i a 0 n m, hb n m, hpos]

private lemma peel_gate (i j a b : ℕ) (cutX cutY gap h k d : ℝ)
    (hg : 0 < gap) (hh : 0 < h) (hk : 0 < k)
    (hd : 0 < d) (hl : d < (j:ℝ)/7200)
    (he : d + 2*(((j:ℝ)+1)/7200+h+k) < 1) :
    Vanish (F:=F) (fun κ n s H => emp κ n s H
      (fun x => plain i a cutX n x - keep d (plain i a cutX) n x)
      (piece j b cutY h k gap n)) := by
  have hpiece : ∀ n, piece j b cutY h k gap n = Z (mark j b cutY h k gap) n :=
    fun n => funext (piece_eq j b cutY h k gap hg n)
  simp_rw [hpiece]
  refine peel F h2 d _ _ hd hl (by linarith) he
    (fun n x => plain i a cutX n x - keep d (plain i a cutX) n x)
    (mark j b cutY h k gap) (mark_valid j b cutY h k gap hh hk hg) ?_ ?_
  · intro n m hm
    exact sub_eq_zero.mpr (ite_eq_left hm).symm
  · refine Or.inl ⟨?_, @mark_bound j b cutY h k gap hg, clipped_bound j b cutY h k gap hg⟩
    intro n m
    dsimp only [keep]
    split
    · rw [sub_self, abs_zero]
      positivity
    · rw [sub_zero]
      exact (plain_bound i a cutX n m).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

set_option maxHeartbeats 800000 in
lemma steps (i j a b : ℕ) (cutX cutY gap h k d : ℝ)
    (hx : 0 < cutX) (hy : 0 < cutY) (hg : 0 < gap)
    (hxl : cutX < (j:ℝ)/7200) (hxe : cutX + 2*(((j:ℝ)+1)/7200) < 1)
    (hyl : cutY < (i:ℝ)/7200) (hye : cutY + 2*(((i:ℝ)+1)/7200) < 1)
    (hgh : gap ≤ h) (hgk : gap ≤ k) (hh : h < cutY) (hk : k < cutY)
    (hd : 0 < d) (hl : d < (j:ℝ)/7200) (he : d + 2*(((j:ℝ)+1)/7200+h+k) < 1) :
    Vanish (F:=F) (fun κ n s H =>
      emp κ n s H (plain i a 0 n) (plain j b 0 n) -
      emp κ n s H (keep d (plain i a cutX) n) (piece j b cutY h k gap n)) := by
  have h₁ := peel_plain F h2 i j a b 0 cutX hx hxl hxe (plain i a cutX)
    (plain_zero i a cutX) (plain_eight i a cutX)
  have h₂ := van_flip F h2
    (fun n y => plain j b 0 n y - piece j b cutY h k gap n y) (plain i a cutX)
    (peel_plain F h2 j i b a cutX cutY hy hyl hye (piece j b cutY h k gap)
      (piece_zero j b cutY h k gap hg hgh hgk hh hk) (piece_eight j b cutY h k gap hg))
  have h₃ := peel_gate F h2 i j a b cutX cutY gap h k d hg (hg.trans_le hgh)
    (hg.trans_le hgk) hd hl he
  simp_rw [emp_sub] at h₁ h₃
  simp_rw [emp_sub_right] at h₂
  have hv := van_add (van_add h₁ h₂) h₃
  simpa only [sub_add_sub_cancel] using hv

end
end Hat
