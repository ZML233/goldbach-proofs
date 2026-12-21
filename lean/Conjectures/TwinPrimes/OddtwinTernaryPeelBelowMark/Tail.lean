import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark.Defs
import Conjectures.TwinPrimes.OddtwinTernaryPeelingSecond.Tail

namespace Below
open Finset Polynomial FqtShort TubeSieve
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def tailSum (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) : ℝ :=
  ∑ X ∈ mon F n,
    let Y := C (s : F) * X + h
    if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ shape X, cutoff κ n < j) ∧ (∀ j ∈ shape Y, cutoff κ n < j) ∧
        (κ⁻¹ ^ 12) ^ 8 < (2 : ℝ) ^ (shape X).card
    then peeled n (shape X) * side n (shape X) (shape Y)
    else 0

theorem tail_bound (ho : Odd (Fintype.card F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ (s : Fˣ) (h : F[X]), h ≠ 0 →
        (n : ℝ) ^ 2 / (orderF F ^ n * sing h) * |tailSum κ n s h| ≤ ε := by
  -- 用与第一个多项式无关的上界控制 side，便可使用双变量尾项估计。
  obtain ⟨k, hk, htail⟩ := OddtwinPeelTail.high_omega_tail_vanish
    (F := F) (C_f := 14) (f := fun n m => |peeled n m|)
    (g := fun _ m => (2 : ℝ) ^ m.card) ho (by norm_num)
    (fun n m => (abs_abs _).le.trans (peel_bound n m))
    (fun _ m => (abs_of_nonneg (show 0 ≤ (2 : ℝ) ^ m.card by positivity)).le) hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [htail κ hκ hκk] with n hn
  intro s h hh
  have hq : 0 < orderF F := FqtShort.order_pos
  have hs : 0 < sing h := TubeSieve.sing_pos ho hh
  have hscale : 0 ≤ (n : ℝ) ^ 2 / (orderF F ^ n * sing h) := by positivity
  refine (mul_le_mul_of_nonneg_left ?_ hscale).trans (hn s h hh)
  unfold tailSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  dsimp only
  split_ifs
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left
      (side_bound n (shape X) (shape (C (s : F) * X + h))) (abs_nonneg _)).trans (le_abs_self _)
  · exact (abs_zero : |(0 : ℝ)| = 0).le

end
end Below
