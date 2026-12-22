import Mathlib

namespace FSin
open Finset

noncomputable def A (N k x : ℕ) : ℝ := 2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ)

lemma cosZ {N x : ℕ} (hx : 0 < x) (h : x < N) :
    (∑ k ∈ range N, Real.cos (A N k x)) = 0 := by
  have hN : (0:ℝ) < N := by exact_mod_cast hx.trans h
  let a := 2 * Real.pi * (x:ℝ) / (N:ℝ)
  have ha : a/2 = Real.pi * (x:ℝ) / N := by unfold a; ring
  have hs : 0 < Real.sin (a/2) := by
    rw [ha]
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · exact (div_lt_iff₀ hN).mpr (mul_lt_mul_of_pos_left (by exact_mod_cast h) Real.pi_pos)
  have he : (N:ℝ)*a/2 = (x:ℝ)*Real.pi := by unfold a; field_simp
  have hc := Real.sin_mul_sum_cos N a 0
  rw [he, Real.sin_nat_mul_pi, zero_mul] at hc
  have ht := (mul_eq_zero.mp hc).resolve_left hs.ne'
  refine Eq.trans (sum_congr rfl ?_) ht
  intro k _
  congr 1
  unfold A a
  ring

lemma cosD {N x y : ℕ} (hx : x < N) (hy : y < N) :
    (∑ k ∈ range N, Real.cos (A N k x - A N k y)) =
    if x = y then (N:ℝ) else 0 := by
  split
  · subst y
    simp
  next h =>
    rcases lt_or_gt_of_ne h with hl|hl
    · refine Eq.trans (sum_congr rfl ?_) (cosZ (N := N) (x := y-x) (by omega) (by omega))
      intro k _
      rw [← Real.cos_neg]
      congr 1
      unfold A
      rw [Nat.cast_sub hl.le]
      ring
    · refine Eq.trans (sum_congr rfl ?_) (cosZ (N := N) (x := x-y) (by omega) (by omega))
      intro k _
      congr 1
      unfold A
      rw [Nat.cast_sub hl.le]
      ring


lemma Aadd (N k x y : ℕ) : A N k (x+y) = A N k x + A N k y := by
  unfold A
  push_cast
  ring

lemma shift {N h x y : ℕ} (hx : x ∈ Ico 1 (N/2)) (hy : y ∈ Ico 1 (N/2))
    (hh : 0 < h) (hN : 2*h < N) :
    4 * (∑ k ∈ range N, Real.cos (A N k h) * Real.sin (A N k x) * Real.sin (A N k y)) =
      (N:ℝ) * ((if x+h=y ∨ y+h=x then (1:ℝ) else 0) -
        (if x+y=h then 1 else 0) - (if x+y=N-h then 1 else 0)) := by
  obtain ⟨hx,hx'⟩ := mem_Ico.mp hx
  obtain ⟨hy,hy'⟩ := mem_Ico.mp hy
  calc
    _ = (∑ k ∈ range N, Real.cos (A N k (x+h) - A N k y)) +
        (∑ k ∈ range N, Real.cos (A N k (y+h) - A N k x)) -
        (∑ k ∈ range N, Real.cos (A N k (x+y) - A N k h)) -
        (∑ k ∈ range N, Real.cos (A N k (x+y) - A N k (N-h))) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hc : A N k (x+y) - A N k (N-h) =
          (A N k (x+y) + A N k h) - k * (2 * Real.pi) := by
        unfold A
        rw [Nat.cast_sub (by omega : h ≤ N)]
        field_simp; ring
      rw [hc, Real.cos_sub_nat_mul_two_pi]
      simp only [Aadd,Real.cos_sub,Real.cos_add,Real.sin_add]
      ring
    _ = _ := by
      rw [cosD (by omega) (by omega), cosD (by omega) (by omega),
          cosD (by omega) (by omega), cosD (by omega) (by omega)]
      split_ifs <;> first | omega | ring

lemma shifted {N h : ℕ} (hh : 0 < h) (hN : 2*h < N) (u v : ℕ → ℝ) :
    4 * (∑ k ∈ range N, Real.cos (A N k h) * (∑ x ∈ Ico 1 (N/2), u x * Real.sin (A N k x)) *
      (∑ y ∈ Ico 1 (N/2), v y * Real.sin (A N k y))) =
    (N:ℝ) * ∑ x ∈ Ico 1 (N/2), ∑ y ∈ Ico 1 (N/2), u x * v y *
      ((if x+h=y ∨ y+h=x then (1:ℝ) else 0) -
        (if x+y=h then 1 else 0) - (if x+y=N-h then 1 else 0)) := by
  conv_lhs =>
    arg 2
    arg 2
    ext k
    rw [mul_sum _ _ (Real.cos (A N k h)), sum_mul]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  conv_lhs =>
    arg 2
    arg 2
    ext k
    rw [mul_sum]
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_left_comm (N:ℝ) (u x * v y), ← shift hx hy hh hN]
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun k _ => by ring

end FSin

theorem Conjectures.Goldbach.FerrCosineShiftSineBoundary : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let d := fun x : ℕ => P x - P (N-x)
    let S := fun (w : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, w x * d x * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    ∀ u v : ℕ → ℝ,
    ∀ h : ℕ, 0 < h → 2*h < N →
    4 * (∑ k ∈ K, Real.cos (2 * Real.pi * (k:ℝ) * (h:ℝ) / (N:ℝ)) * S u k * S v k) =
      (N:ℝ) * ∑ x ∈ X, ∑ y ∈ X, u x * d x * v y * d y *
        ((if x+h=y ∨ y+h=x then (1:ℝ) else 0) - (if x+y=h then 1 else 0) - (if x+y=N-h then 1 else 0))) := by
  classical
  intro N hN he X K P d S u v h hh hn
  refine (FSin.shifted hh hn (fun x => u x * d x) (fun y => v y * d y)).trans ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Finset.sum_congr rfl fun y _ => by ring
