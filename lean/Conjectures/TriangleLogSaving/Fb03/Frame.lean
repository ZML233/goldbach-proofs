import Conjectures.TriangleLogSaving.Fb03.Shift

noncomputable section
namespace Rect
open scoped Classical BigOperators
open Finset

private theorem frame_pair (X : ℕ) (g : ℤ → ℕ → ℝ) :
    (𝔼 i ∈ range (Y X), 𝔼 u ∈ range (Y X), g ((i : ℤ) - u) i) =
      2 * (𝔼 a ∈ dirs X, 𝔼 i ∈ range (Y X), mask X a i * g a i) := by
  rw [expect_comm (dirs X) (range (Y X)), mul_expect]
  refine expect_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hs : (∑ u ∈ range (Y X), g ((i : ℤ) - u) i) =
      ∑ a ∈ dirs X, mask X a i * g a i := by
    simp only [mask, ite_mul, one_mul, zero_mul, ← sum_filter]
    refine sum_bij (fun u _ => (i : ℤ) - u) ?_ ?_ ?_ ?_
    · intro u hu
      rw [mem_range] at hu
      simp only [mem_filter, dirs, mem_Ico]
      omega
    · intro u _ v _ huv
      omega
    · intro a ha
      rw [mem_filter] at ha
      exact ⟨((i : ℤ) - a).toNat, mem_range.mpr (by omega), by omega⟩
    · intro u _
      rfl
  have hd : (dirs X).card = 2 * Y X := by
    rw [dirs, Int.card_Ico]
    omega
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, hs, card_range, hd,
    Nat.cast_mul, Nat.cast_ofNat]
  have hy : 0 < (Y X : ℝ) := by unfold Y; positivity
  field_simp

private theorem frame_both (X : ℕ) (g : ℤ → ℕ → ℤ → ℕ → ℝ) :
    (𝔼 i ∈ range (Y X), 𝔼 u ∈ range (Y X), 𝔼 j ∈ range (Y X), 𝔼 v ∈ range (Y X),
      g ((i : ℤ) - u) i ((j : ℤ) - v) j) =
      4 * (𝔼 a ∈ dirs X, 𝔼 b ∈ dirs X, 𝔼 i ∈ range (Y X), 𝔼 j ∈ range (Y X),
        mask X a i * mask X b j * g a i b j) := by
  have hin (a : ℤ) (i : ℕ) := frame_pair X (g a i)
  simp_rw [hin]
  rw [frame_pair X (fun a i =>
    2 * (𝔼 b ∈ dirs X, 𝔼 j ∈ range (Y X), mask X b j * g a i b j))]
  simp_rw [mul_expect, expect_comm (range (Y X)) (dirs X)]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ =>
    expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  ring

private def frame_form {X : ℕ} (f : Z X → ℝ) (a : ℤ) (i : ℕ) (b : ℤ) (j : ℕ) (z : Z X) :=
  f z * f (z + (a:Z X)*j) * f (z + (b:Z X)*i) *
    f (z + (a:Z X)*j + (b:Z X)*i - (a:Z X)*b)

private theorem frame_shift {X : ℕ} (f : Z X → ℝ) (i u j v : ℕ) :
    (𝔼 z, row f z i j * row f z u j * row f z i v * row f z u v) =
      𝔼 z, frame_form f ((i : ℤ) - u) i ((j : ℤ) - v) j z := by
  refine Fintype.expect_equiv (Equiv.subRight ((i : Z X) * j)) _ _ fun z => ?_
  simp only [row, frame_form, Equiv.subRight_apply, Int.cast_sub, Int.cast_natCast]
  ring_nf

theorem cycle_split {X : ℕ} (f : Z X → ℝ) :
    (𝔼 z, cycle f z) = 4 * (𝔼 a ∈ dirs X, 𝔼 b ∈ dirs X, slice f a b) := by
  unfold cycle
  simp_rw [expect_comm (univ : Finset (Z X)) (range (Y X)), frame_shift]
  rw [frame_both X (fun a i b j => 𝔼 z, frame_form f a i b j z)]
  unfold slice frame_form
  simp_rw [mul_expect, expect_comm (univ : Finset (Z X)) (range (Y X))]

end Rect
end
