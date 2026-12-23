import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real

namespace OddCyclePacking

private def angle {m : ℕ} (q : ℝ) (j : Fin m) : ℝ := 2 * q * j.val

-- There is no frequency at the antipode of an odd cycle.
private lemma weight {m : ℕ} (ho : Odd m) {q : ℝ} (hq : 0 < q)
    (hmq : (m : ℝ) * q = π) (j : Fin m) : 0 ≤ cos q + cos (angle q j) := by
  obtain ⟨r, hr⟩ := ho
  have ha : 0 ≤ angle q j := by unfold angle; positivity
  have hb : angle q j ≤ 2 * π := by
    have a : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    unfold angle
    nlinarith [mul_le_mul_of_nonneg_right a hq.le]
  rcases (show 2*j.val + 1 ≤ m ∨ m + 1 ≤ 2*j.val by omega) with h | h
  · have h' : 2 * (j.val : ℝ) + 1 ≤ m := by exact_mod_cast h
    have hi : q ≤ π - angle q j := by
      unfold angle
      nlinarith [mul_le_mul_of_nonneg_right h' hq.le]
    have H := cos_le_cos_of_nonneg_of_le_pi hq.le (by linarith : π - angle q j ≤ π) hi
    rw [cos_pi_sub] at H
    linarith
  · have h' : (m : ℝ) + 1 ≤ 2 * j.val := by exact_mod_cast h
    have hi : q ≤ angle q j - π := by
      unfold angle
      nlinarith [mul_le_mul_of_nonneg_right h' hq.le]
    have H := cos_le_cos_of_nonneg_of_le_pi hq.le (by linarith : angle q j - π ≤ π) hi
    rw [cos_sub_pi] at H
    linarith

private lemma wave {m : ℕ} {q : ℝ} (hq : 0 < q)
    (hmq : (m : ℝ) * q = π) (d : ℕ) (hd : 0 < d) (hdm : d < m) :
    ∑ j : Fin m, cos ((d : ℝ) * angle q j) = 0 := by
  have ha : 0 < (2 * (d : ℝ) * q) / 2 := by positivity
  have hb : (2 * (d : ℝ) * q) / 2 < π := by
    have h : (d : ℝ) < m := by exact_mod_cast hdm
    nlinarith [mul_lt_mul_of_pos_right h hq]
  have h := Real.sin_mul_sum_cos m (2 * (d : ℝ) * q) 0
  rw [show (m : ℝ) * (2 * (d : ℝ) * q) / 2 = d * π by
    rw [← hmq]; ring, Real.sin_nat_mul_pi, zero_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (sin_pos_of_pos_of_lt_pi ha hb).ne'
  simp only [add_zero] at hz
  rw [← Fin.sum_univ_eq_sum_range] at hz
  convert hz using 1
  refine sum_congr rfl fun j _ => ?_
  unfold angle
  ring_nf

-- Multiplication by the cosine shifts a Fourier frequency by one in either direction.
private lemma vanish {m : ℕ} {q : ℝ} (hq : 0 < q) (hmq : (m : ℝ) * q = π)
    (d : ℕ) (hd : 2 ≤ d) (hdm : d + 1 < m) :
    ∑ j : Fin m, (cos q + cos (angle q j)) * cos ((d : ℝ) * angle q j) = 0 := by
  have e (a : ℝ) : (cos q + cos a) * cos ((d : ℝ) * a) =
      cos q * cos ((d : ℝ) * a) +
        (cos (((d - 1 : ℕ) : ℝ) * a) + cos (((d + 1 : ℕ) : ℝ) * a)) / 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_add, Nat.cast_one,
        sub_mul (d : ℝ) 1, add_mul (d : ℝ) 1, one_mul, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib,
    wave hq hmq d (by omega) (by omega), wave hq hmq (d-1) (by omega) (by omega),
    wave hq hmq (d+1) (by omega) hdm]
  ring

private noncomputable def vec {m : ℕ} (q : ℝ) (x : Fin m) (p : Fin m × Bool) : ℝ :=
  Real.sqrt ((cos q + cos (angle q p.1)) / (1 + cos q)) *
    if p.2 then sin (x.val * angle q p.1) else cos (x.val * angle q p.1)

private lemma dot {m : ℕ} (ho : Odd m) {q : ℝ} (hq : 0 < q)
    (hmq : (m : ℝ) * q = π) (hc : 0 < cos q)
    (x y : Fin m) (d : ℕ) (hd : x.val = y.val + d) :
    (∑ p, vec q x p * vec q y p) =
      (∑ j : Fin m, (cos q + cos (angle q j)) * cos ((d : ℝ) * angle q j)) / (1 + cos q) := by
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  have hr := Real.sq_sqrt (div_nonneg (weight ho hq hmq j) (by linarith : 0 ≤ 1 + cos q))
  have hangle : (d : ℝ) * angle q j = x.val * angle q j - y.val * angle q j := by
    rw [hd, Nat.cast_add]
    ring
  rw [Fintype.sum_bool, hangle, Real.cos_sub]
  simp only [vec, Bool.false_eq_true, ↓reduceIte]
  linear_combination (cos (x.val * angle q j) * cos (y.val * angle q j) +
    sin (x.val * angle q j) * sin (y.val * angle q j)) * hr

private lemma perpendicular {m : ℕ} (ho : Odd m) {q : ℝ} (hq : 0 < q)
    (hmq : (m : ℝ) * q = π) (hc : 0 < cos q) (x y : Fin m)
    (hlt : y.val < x.val) (hx : (x.val + 1) % m ≠ y.val) (hy : (y.val + 1) % m ≠ x.val) :
    ∑ p, vec q x p * vec q y p = 0 := by
  rw [Nat.mod_eq_of_lt (by omega : y.val + 1 < m)] at hy
  have hdm : x.val - y.val + 1 < m := by
    by_contra h
    rw [show x.val + 1 = m by omega, Nat.mod_self] at hx
    omega
  rw [dot ho hq hmq hc x y (x.val - y.val) (by omega),
    vanish hq hmq _ (by omega) hdm, zero_div]
-- Expanding the square and exchanging finite sums gives the total energy.
private lemma energy {X J : Type} [Fintype J] (S : Finset X) (u : X → J → ℝ)
    (d : ℝ) (diag : ∀ x ∈ S, ∑ j, u x j * u x j = d)
    (orth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ j, u x j * u y j = 0) :
    ∑ j, (∑ x ∈ S, u x j)^2 = (S.card : ℝ) * d := by
  classical
  calc
    _ = ∑ j, ∑ x ∈ S, ∑ y ∈ S, u x j * u y j := by
      simp only [sq, sum_mul]
      simp only [mul_sum]
    _ = ∑ x ∈ S, ∑ j, ∑ y ∈ S, u x j * u y j := sum_comm
    _ = ∑ _x ∈ S, d := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_comm, sum_eq_single_of_mem x hx]
      · exact diag x hx
      · exact fun y hy hyx => orth x hx y hy (Ne.symm hyx)
    _ = _ := by simp

private lemma word_dot {m k : ℕ} (v : Fin m → (Fin m × Bool) → ℝ) (x y : Fin k → Fin m) :
    (∑ w : Fin k → (Fin m × Bool), (∏ i, v (x i) (w i)) * (∏ i, v (y i) (w i))) =
      ∏ i, ∑ j, v (x i) j * v (y i) j := by
  rw [Fintype.prod_sum (fun (i : Fin k) (j : (Fin m × Bool)) => v (x i) j * v (y i) j)]
  simp only [prod_mul_distrib]

end OddCyclePacking

open OddCyclePacking

theorem Conjectures.ZeroErrorCodes.LovaszOddCycles : (by
  classical
  exact
    let near : (m : ℕ) → Fin m → Fin m → Prop :=
      fun m s t => s = t ∨ (s.val + 1) % m = t.val ∨ (t.val + 1) % m = s.val
    let Indep : (m k : ℕ) → Finset (Fin k → Fin m) → Prop :=
      fun m k S => ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ i : Fin k, ¬ near m (x i) (y i)
    ∀ (m k : ℕ) (S : Finset (Fin k → Fin m)), 3 ≤ m → Odd m → Indep m k S → (S.card : ℝ) ≤ ((m : ℝ) * Real.cos (Real.pi / m) / (1 + Real.cos (Real.pi / m))) ^ k) := by
  classical
  intro _near _indep m k S hm ho hS
  let q := π / (m : ℝ)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq : 0 < q := by unfold q; positivity
  have hmq : (m : ℝ) * q = π := mul_div_cancel₀ _ hm0.ne'
  have hc : 0 < cos q := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos]
    · nlinarith [mul_le_mul_of_nonneg_right hm3 hq.le]
  let v := @vec m q
  let j0 : Fin m × Bool := (⟨0, by omega⟩, false)
  have v0 (x : Fin m) : v x j0 = 1 := by
    have hn : 1 + cos q ≠ 0 := by linarith
    simp [v, j0, vec, angle, add_comm (cos q) 1, div_self hn]
  have vd (x : Fin m) :
      ∑ p, v x p * v x p = (m : ℝ) * cos q / (1 + cos q) := by
    have hz : ∑ j : Fin m, cos (angle q j) = 0 := by
      simpa using wave hq hmq 1 (by decide) (by omega)
    unfold v
    rw [dot ho hq hmq hc x x 0 (by omega)]
    simp [sum_add_distrib, hz]
  have vo (x y : Fin m) (hne : ¬ (x = y ∨ (x.val + 1) % m = y.val ∨ (y.val + 1) % m = x.val)) :
      ∑ p, v x p * v y p = 0 := by
    simp only [not_or] at hne
    rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun e => hne.1 (Fin.ext e)) with h | h
    · simp_rw [mul_comm (v x _)]
      exact perpendicular ho hq hmq hc y x h hne.2.2 hne.2.1
    · exact perpendicular ho hq hmq hc x y h hne.2.1 hne.2.2
  let u (x : Fin k → Fin m) (w : Fin k → (Fin m × Bool)) := ∏ i, v (x i) (w i)
  have diag : ∀ x ∈ S, ∑ w, u x w * u x w = ((m : ℝ) * cos q / (1 + cos q))^k := by
    intro x _
    unfold u
    rw [word_dot]
    simp [vd, div_pow]
  have orth : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∑ w, u x w * u y w = 0 := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hS x hx y hy hxy
    unfold u
    rw [word_dot]
    exact prod_eq_zero (mem_univ i) (vo (x i) (y i) hi)
  have hsq : (S.card : ℝ)^2 ≤ S.card * ((m : ℝ) * cos q / (1 + cos q))^k := by
    rw [← energy S u _ diag orth]
    have h := single_le_sum (s := univ)
      (f := fun w => (∑ x ∈ S, u x w)^2)
      (fun w _ => sq_nonneg _) (mem_univ (fun _ : Fin k => j0))
    simpa [u, v0] using h
  have hc : (S.card : ℝ) ≤ ((m : ℝ) * cos q / (1 + cos q))^k := by
    by_cases h : S.card = 0
    · rw [h, Nat.cast_zero]
      positivity
    rw [sq] at hsq
    exact le_of_mul_le_mul_left hsq (by exact_mod_cast Nat.pos_of_ne_zero h)
  exact hc
