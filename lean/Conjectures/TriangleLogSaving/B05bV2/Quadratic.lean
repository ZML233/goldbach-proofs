import Conjectures.TriangleLogSaving.B05bV2.Phase

/-! Twice summing by parts on a short quadratic progression. -/

noncomputable section
namespace TLSJoin
open Finset

def pole (w : ℂ) : ℂ := (1-w)⁻¹

theorem pole_id (w : ℂ) (hw : 1-w ≠ 0) : (1-w) * pole w = 1 :=
  mul_inv_cancel₀ hw

theorem pole_sub (w z : ℂ) (hw : 1-w ≠ 0) (hz : 1-z ≠ 0) :
    pole w - pole z = (w-z) * pole w * pole z := by
  unfold pole
  field_simp
  ring

theorem pole_control {w : ℂ} {B : ℝ}
    (h : 1 ≤ B * ‖1-w‖) : 1-w ≠ 0 ∧ ‖pole w‖ ≤ B := by
  have hn : 1-w ≠ 0 := fun e => by rw [e,norm_zero,mul_zero] at h; linarith
  refine ⟨hn, ?_⟩
  rw [pole, norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
  exact h

private lemma cubic_bound {x y z r : ℂ} {B d : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ d)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) (hr : ‖r‖ ≤ d)
    (hxy : ‖y-x‖ ≤ d * B^2) (hyz : ‖z-y‖ ≤ d * B^2) :
    ‖r * (y-1) * z^2 - r * (x-1) * y^2‖ ≤ 5 * d^2 * B^4 := by
  have hx' : ‖x-1‖ ≤ 2*B := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hp : ‖z+y‖ ≤ 2*B := (norm_add_le _ _).trans (by linarith)
  have hB' : 0 ≤ B := by linarith
  rw [show r * (y-1) * z^2 - r * (x-1) * y^2 =
      r * ((y-x) * z^2 + (x-1) * (z-y) * (z+y)) by ring, norm_mul]
  refine (mul_le_mul hr (norm_add_le _ _) (norm_nonneg _) hd).trans ?_
  simp only [norm_mul, norm_pow]
  calc
    _ ≤ d * (d * B^2 * B^2 + 2*B * (d * B^2) * (2*B)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 500000 in
theorem quadratic_bound (V a : ℕ → ℂ) (r : ℂ) (m : ℕ) (B d : ℝ)
    (hB : 1 ≤ B) (hd : 0 ≤ d) (hr : ‖r-1‖ ≤ d)
    (hV : ∀ i : ℕ, ‖V i‖ = 1) (ha : ∀ i : ℕ, ‖a i‖ = 1)
    (hstep : ∀ i, V (i+1) = V i * a i)
    (hratio : ∀ i, a (i+1) = a i * r)
    (hb : ∀ i ≤ m, 1-a i ≠ 0 ∧ ‖pole (a i)‖ ≤ B) :
    ‖(∑ i ∈ range m, V i) + V m * pole (a m) - V 0 * pole (a 0)‖ ≤
      4 * d * B^3 + m * (5 * d^2 * B^4) := by
  let b := fun i => pole (a i)
  have bB (i : ℕ) (hi : i ≤ m) : ‖b i‖ ≤ B := (hb i hi).2
  have b_id (i : ℕ) (hi : i ≤ m) : (1-a i) * b i = 1 :=
    pole_id _ (hb i hi).1
  have db (i : ℕ) (hi : i < m) :
      b (i+1) - b i = (r-1) * (b i - 1) * b (i+1) := by
    have hx : a i * b i = b i - 1 := by
      have ht := b_id i hi.le
      rw [sub_mul, one_mul] at ht
      linear_combination -ht
    calc
      _ = (a (i+1) - a i) * b (i+1) * b i :=
        pole_sub _ _ (hb (i+1) hi).1 (hb i hi.le).1
      _ = _ := by rw [← hx, hratio]; ring
  have db_le (i : ℕ) (hi : i < m) : ‖b (i+1) - b i‖ ≤ d * B^2 := by
    have hx : ‖a (i+1) - a i‖ ≤ d := by
      rw [hratio, ← mul_sub_one, norm_mul, ha, one_mul]
      exact hr
    rw [show b (i+1) - b i = (a (i+1) - a i) * b (i+1) * b i from
      pole_sub _ _ (hb (i+1) hi).1 (hb i hi.le).1, norm_mul, norm_mul, sq, ← mul_assoc]
    have hB' : 0 ≤ B := by linarith
    exact mul_le_mul (mul_le_mul hx (bB (i+1) hi) (norm_nonneg _) hd) (bB i hi.le)
      (norm_nonneg _) (by positivity)
  let H := fun i => (r-1) * (b i - 1) * b (i+1)^2
  have hterm (i : ℕ) (hi : i < m) : V i + (V (i+1) * b (i+1) - V i * b i) =
      (V (i+1) - V (i+1+1)) * H i := by
    calc
      _ = V (i+1) * (b (i+1) - b i) := by
        rw [hstep]
        linear_combination -V i * b_id i hi.le
      _ = _ := by
        rw [db i hi, hstep (i+1)]
        unfold H
        linear_combination -(V (i+1) * (r-1) * (b i-1) * b (i+1)) * b_id (i+1) hi
  have hsum := sum_congr (s₁ := range m) rfl (fun i hi => hterm i (mem_range.mp hi))
  rw [sum_add_distrib, sum_range_sub (fun i => V i * b i)] at hsum
  change ‖(∑ i ∈ range m, V i) + V m * b m - V 0 * b 0‖ ≤ _
  rw [add_sub_assoc, hsum]
  have hB' : 0 ≤ B := by linarith
  rw [show 4 * d * B^3 = 2 * (2*d*B^3) by ring]
  apply telescoping_bound (fun i => V (i+1)) H m _ _ (by positivity) (by positivity)
    (fun i => (hV _).le)
  · intro i hi
    have hx : ‖b i - 1‖ ≤ 2 * B :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [bB i hi.le])
    simp only [H, norm_mul, norm_pow]
    calc
      _ ≤ d * (2 * B) * B^2 := by gcongr; exact bB (i+1) hi
      _ = _ := by ring
  · intro i hi
    exact cubic_bound hB hd (bB i (by omega)) (bB (i+1) hi.le) (bB (i+1+1) hi) hr
      (db_le i (by omega)) (db_le (i+1) hi)

end TLSJoin
