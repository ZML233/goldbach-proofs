import Conjectures.TriangleLogSaving.By12.Layout

noncomputable section
namespace BY
open scoped Classical
open Finset

variable {P : Finset ℕ} {m : ℕ}

private theorem color_away (x z : Pick P m) :
    away x z ↔ univ.map x ⊆ (univ.map z)ᶜ := by
  rw [subset_compl_iff_disjoint_right, disjoint_left]
  constructor
  · intro h a ha hb
    obtain ⟨i, _, hi⟩ := mem_map.mp ha
    obtain ⟨j, _, hj⟩ := mem_map.mp hb
    exact h i j (hi.trans hj.symm)
  · intro h i j e
    exact h (mem_map.mpr ⟨i, mem_univ _, e⟩) (mem_map.mpr ⟨j, mem_univ _, rfl⟩)

private def red (s : Finset ↥P) (f : Pick P m → ℝ) (x : Pick P m) : ℝ :=
  if univ.map x ⊆ s then f x else 0

private def blue (s : Finset ↥P) (g : Pick P m → ℝ) (z : Pick P m) : ℝ :=
  if s ⊆ (univ.map z)ᶜ then g z else 0

private theorem color_term (f g : Pick P m → ℝ) (x z y : Pick P m) :
    (2:ℝ)^P.card * (if away x z then (f x * bil x y) * (g z * bil z y) else 0) =
    (4:ℝ)^m * ∑ s : Finset ↥P, (red s f x * bil x y) * (blue s g z * bil z y) := by
  have e : (∑ s : Finset ↥P, (red s f x * bil x y) * (blue s g z * bil z y)) =
      ∑ _s ∈ Icc (univ.map x) (univ.map z)ᶜ, (f x * bil x y) * (g z * bil z y) := by
    calc
      _ = ∑ s : Finset ↥P, if s ∈ Icc (univ.map x) (univ.map z)ᶜ then
            (f x * bil x y) * (g z * bil z y) else 0 := by
        refine sum_congr rfl fun s _ => ?_
        simp only [mem_Icc]
        by_cases hx : univ.map x ⊆ s <;> by_cases hz : s ⊆ (univ.map z)ᶜ <;>
          simp [red, blue, hx, hz]
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [e]
  by_cases h : away x z
  · have hs := (color_away x z).mp h
    have he := card_le_card hs
    simp only [card_map, card_compl, card_univ, Fintype.card_fin, Fintype.card_coe] at he
    rw [ite_eq_left h, sum_const, card_Icc_finset hs, nsmul_eq_mul]
    simp only [card_map, card_compl, card_univ, Fintype.card_fin, Fintype.card_coe,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc ((4:ℝ)^m), show (4:ℝ) = 2^2 by norm_num, ← pow_mul, ← pow_add,
      show 2*m + (P.card - m - m) = P.card by omega]
  · have hs : ¬ univ.map x ≤ (univ.map z)ᶜ := mt (color_away x z).mpr h
    rw [ite_eq_right h, Icc_eq_empty hs, sum_empty, mul_zero, mul_zero]

private def colorFree (f g h : Pick P m → ℝ) : ℝ :=
  ∑ y : Pick P m, h y * ((∑ x, f x * bil x y) * ∑ z, g z * bil z y)

private theorem colorFree_le {A : ℝ} (hA : Energy P m A)
    (f g h : Pick P m → ℝ) (hf : bounded f) (hg : bounded g) (hh : bounded h) :
    |colorFree f g h| ≤ A := by
  have point (y : Pick P m) (a b : ℝ) : |h y * (a * b)| ≤ (a^2 + b^2) / 2 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |a * b| := mul_le_mul_of_nonneg_right (hh y) (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul, abs_le]
        constructor
        · linarith [sq_nonneg (a+b)]
        · linarith [sq_nonneg (a-b)]
  unfold colorFree
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y : Pick P m, ((∑ x, f x * bil x y)^2 + (∑ z, g z * bil z y)^2) / 2 :=
      sum_le_sum fun y _ => point y _ _
    _ ≤ A := by
      rw [← Finset.sum_div, sum_add_distrib]
      linarith [hA f hf, hA g hg]

private theorem color_eq (f g h : Pick P m → ℝ) :
    (2:ℝ)^P.card * boxSum f g h =
      (4:ℝ)^m * ∑ s : Finset ↥P, colorFree (red s f) (blue s g) h := by
  unfold boxSum colorFree
  conv_rhs =>
    arg 2
    rw [sum_comm]
  rw [mul_sum, mul_sum _ _ ((4:ℝ)^m)]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, mul_left_comm, mul_left_comm ((4:ℝ)^m)]
  congr 1
  simp_rw [sum_mul_sum]
  conv_rhs =>
    arg 2
    rw [sum_comm]
  rw [mul_sum, mul_sum _ _ ((4:ℝ)^m)]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs =>
    arg 2
    rw [sum_comm]
  rw [mul_sum, mul_sum _ _ ((4:ℝ)^m)]
  exact sum_congr rfl fun z _ => color_term f g x z y

theorem box_le {P : Finset ℕ} {A : ℝ} (hA : Energy P m A)
    (f g h : Pick P m → ℝ) (hf : bounded f) (hg : bounded g) (hh : bounded h) :
    |boxSum f g h| ≤ (4:ℝ)^m * A := by
  have hs (s : Finset ↥P) : |colorFree (red s f) (blue s g) h| ≤ A := by
    refine colorFree_le hA _ _ h ?_ ?_ hh
    · intro x
      unfold red
      split
      · exact hf x
      · simp
    · intro z
      unfold blue
      split
      · exact hg z
      · simp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^P.card by positivity)
  rw [← abs_of_pos (show (0:ℝ) < 2^P.card by positivity), ← abs_mul, color_eq, abs_mul,
    abs_of_pos (show (0:ℝ) < 4^m by positivity)]
  calc
    _ ≤ (4:ℝ)^m * ∑ _s : Finset ↥P, A :=
      mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun s _ => hs s)) (by positivity)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset, Fintype.card_coe,
        Nat.cast_pow, Nat.cast_ofNat, abs_of_pos (show (0:ℝ) < 2^P.card by positivity),
        mul_left_comm]

end BY
end
