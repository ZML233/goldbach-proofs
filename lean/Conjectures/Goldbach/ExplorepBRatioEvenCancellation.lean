import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

private lemma pair_factor_le (t : ℝ) :
    (1 + Real.cos t) ^ 2 + (Real.sin t) ^ 2 ≤ (Real.pi - t) ^ 2 := by
  set u : ℝ := (Real.pi - t) / 2
  have ht : t = Real.pi - 2 * u := by simp [u]; ring
  have hcos : Real.cos t = 2 * (Real.sin u) ^ 2 - 1 := by
    rw [ht, Real.cos_pi_sub, Real.cos_two_mul]
    have hu := Real.sin_sq_add_cos_sq u
    linarith
  have h1 := Real.sin_sq_add_cos_sq t
  have habs : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  have hsq : (Real.sin u) ^ 2 ≤ u ^ 2 := by
    have hsin := sq_abs (Real.sin u)
    have hu := sq_abs u
    nlinarith [abs_nonneg (Real.sin u), abs_nonneg u, habs]
  have h4u : 4 * u ^ 2 = (Real.pi - t) ^ 2 := by simp [u]; ring
  linarith

private lemma trig_sum_sq_le (m : ℕ) (a : ℕ → ℝ) :
    (∑ k ∈ Finset.range m, Real.cos (a k)) ^ 2 +
      (∑ k ∈ Finset.range m, Real.sin (a k)) ^ 2 ≤ (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    have hdot :
        (∑ k ∈ Finset.range m, Real.cos (a k)) * Real.cos (a m) +
          (∑ k ∈ Finset.range m, Real.sin (a k)) * Real.sin (a m) ≤ (m : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      calc
        ∑ k ∈ Finset.range m,
            (Real.cos (a k) * Real.cos (a m) + Real.sin (a k) * Real.sin (a m))
          ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hk := Real.sin_sq_add_cos_sq (a k)
              have hm := Real.sin_sq_add_cos_sq (a m)
              nlinarith [sq_nonneg (Real.cos (a k) - Real.cos (a m)),
                sq_nonneg (Real.sin (a k) - Real.sin (a m))]
        _ = (m : ℝ) := by simp
    have hm := Real.sin_sq_add_cos_sq (a m)
    nlinarith [ih, hdot, hm]

private lemma even_cos_sum_split (m : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (2 * m), Real.cos ((j : ℝ) * t)) =
      (1 + Real.cos t) * (∑ k ∈ Finset.range m, Real.cos ((2 * (k : ℝ)) * t)) -
        Real.sin t * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ)) * t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have harg : ((2 * m + 1 : ℕ) : ℝ) * t = (2 * (m : ℝ)) * t + t := by
      push_cast; ring
    have harg0 : ((2 * m : ℕ) : ℝ) * t = (2 * (m : ℝ)) * t := by
      push_cast; ring
    rw [harg, harg0, Real.cos_add]
    ring

private lemma even_sin_sum_split (m : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (2 * m), Real.sin ((j : ℝ) * t)) =
      Real.sin t * (∑ k ∈ Finset.range m, Real.cos ((2 * (k : ℝ)) * t)) +
        (1 + Real.cos t) * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ)) * t)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have harg : ((2 * m + 1 : ℕ) : ℝ) * t = (2 * (m : ℝ)) * t + t := by
      push_cast; ring
    have harg0 : ((2 * m : ℕ) : ℝ) * t = (2 * (m : ℝ)) * t := by
      push_cast; ring
    rw [harg, harg0, Real.sin_add]
    ring

private lemma kernel_even_le (m : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (2 * m), Real.cos ((j : ℝ) * t)) ^ 2 +
      (∑ j ∈ Finset.range (2 * m), Real.sin ((j : ℝ) * t)) ^ 2 ≤
        (m : ℝ) ^ 2 * (Real.pi - t) ^ 2 := by
  rw [even_cos_sum_split m t, even_sin_sum_split m t]
  set C : ℝ := ∑ k ∈ Finset.range m, Real.cos ((2 * (k : ℝ)) * t)
  set S : ℝ := ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ)) * t)
  have hfact :
      ((1 + Real.cos t) * C - Real.sin t * S) ^ 2 +
        (Real.sin t * C + (1 + Real.cos t) * S) ^ 2 =
          ((1 + Real.cos t) ^ 2 + (Real.sin t) ^ 2) * (C ^ 2 + S ^ 2) := by ring
  rw [hfact]
  have h1 : (1 + Real.cos t) ^ 2 + (Real.sin t) ^ 2 ≤ (Real.pi - t) ^ 2 :=
    pair_factor_le t
  have h2 : C ^ 2 + S ^ 2 ≤ (m : ℝ) ^ 2 :=
    trig_sum_sq_le m (fun k => (2 * (k : ℝ)) * t)
  calc
    ((1 + Real.cos t) ^ 2 + (Real.sin t) ^ 2) * (C ^ 2 + S ^ 2)
      ≤ (Real.pi - t) ^ 2 * (m : ℝ) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (m : ℝ) ^ 2 * (Real.pi - t) ^ 2 := by ring

theorem Conjectures.Goldbach.ExplorepBRatioEvenCancellation : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N →
    let S := ((Finset.range N) ×ˢ (Finset.range N)).filter (fun a => a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1 * a.2 < N ∧ (N - a.1 * a.2).Prime)
    let x : ℕ × ℕ → ℝ := fun a => Real.pi * (1 - |Real.log (a.2 : ℝ) - Real.log (a.1 : ℝ)| / Real.log (N : ℝ))
    let K : ℕ → ℝ → ℝ := fun h t => (∑ j ∈ Finset.range h, Real.cos ((j : ℝ)*t))^2 + (∑ j ∈ Finset.range h, Real.sin ((j : ℝ)*t))^2
    let B := S.filter (fun a => a.2^2 ≤ N * a.1^2)
    ∀ h : ℕ, Even h → (∑ a ∈ B, K h (x a)) ≤ ((h : ℝ)/2)^2 * ∑ a ∈ B, (Real.pi - x a)^2) := by
  classical
  intro N _hN _hNeven S x K B h hh
  rcases hh with ⟨m, rfl⟩
  have hm_cast : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hm_cast, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ha => ?_
  have h2 : m + m = 2 * m := by ring
  dsimp only [K]
  rw [h2]
  exact kernel_even_le m (x a)
